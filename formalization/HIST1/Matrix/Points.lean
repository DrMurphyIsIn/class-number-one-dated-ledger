import HIST1.Matrix.Defs
import HIST1.Matrix.Embedding
import Mathlib.Data.Fintype.EquivFin

/-!
# HIST1.Matrix.Points: the points `z_i` and the bound `B` (proof §6.1, van Dijk (4))

For `q ≡ 3 (mod 4)` and a prime `p`, with `m₀ = √(p / (2√q))`, `m = ⌈m₀⌉` and `B = m √(q/2)`:
`Z = {a + b ω : |b| ≤ m, |2a + b| ≤ m √q}`, a finite set of at least `p` elements (for `q ≥ 11`), whose elements have
modulus at most `B` and are pairwise distinct mod `p OK` (for `p > 4 √q`). `points q p` is a choice of `p` of them
(van Dijk, hexagon 2610.00568v1, p. 2, (4)).

`Zset` is cut out of the integer box `|b| ≤ m`, `|a| ≤ m (⌈√q⌉ + 1)`, which contains `Z` because `|2a| ≤ m √q + m`.
-/

set_option autoImplicit false

open QuadraticAlgebra

namespace HIST1.VD

/-- `m₀ = √(p / (2 √q))` (proof §6.1). -/
noncomputable def m0 (q p : ℕ) : ℝ := Real.sqrt (p / (2 * Real.sqrt q))

/-- `m = ⌈m₀⌉` (proof §6.1). -/
noncomputable def mOf (q p : ℕ) : ℕ := ⌈m0 q p⌉₊

/-- `B = m √(q/2)` (proof §6.1). -/
noncomputable def Bof (q p : ℕ) : ℝ := mOf q p * Real.sqrt (q / 2)

/-- The box bound for `|a|`: `m (⌈√q⌉ + 1)`. -/
noncomputable def aMax (q p : ℕ) : ℤ := (mOf q p : ℤ) * (⌈Real.sqrt q⌉₊ + 1)

open Classical in
/-- `Z = {a + b ω : |b| ≤ m, |2a + b| ≤ m √q}` (proof §6.1), as a finset of `OK (cq q)`. -/
noncomputable def Zset (q p : ℕ) : Finset (ELEM.OK (ELEM.cq q)) :=
  ((Finset.Icc (-aMax q p) (aMax q p) ×ˢ Finset.Icc (-(mOf q p : ℤ)) (mOf q p)).filter
      (fun ab => |((2 * ab.1 + ab.2 : ℤ) : ℝ)| ≤ mOf q p * Real.sqrt q)).image
    (fun ab => (⟨ab.1, ab.2⟩ : ELEM.OK (ELEM.cq q)))

open Classical in
/-- **The points** `z_0, …, z_(p-1)` (proof §6.1's `z_1, …, z_p`): a choice of `p` elements of `Z` when `Z` has at least
`p` elements (which holds for `q ≥ 11`, proof §6.1 "Count"), and `0` otherwise. -/
noncomputable def points (q p : ℕ) : Fin p → ELEM.OK (ELEM.cq q) :=
  if h : Nonempty (Fin p ↪ Zset q p) then fun i => (Classical.choice h i : ELEM.OK (ELEM.cq q))
  else fun _ => 0

/-- `Δ` at the points of proof §6.1, with `S = ⌊p/40⌋`. -/
noncomputable def Delta (q p : ℕ) : ELEM.OK (ELEM.cq q) := vdDelta p (Sof p) (points q p)

/-- `D = N(Δ)` at the points of proof §6.1, with `S = ⌊p/40⌋`. -/
noncomputable def D (q p : ℕ) : ℤ := vdD p (Sof p) (points q p)

/-! ## The facts of proof §6.1: count, size, distinctness mod `p` -/

section facts

variable {q p : ℕ}

theorem four_mul_cq (hq : q % 4 = 3) : 4 * ELEM.cq q = q + 1 := by unfold ELEM.cq; omega

theorem one_le_cq (hq : q % 4 = 3) : 1 ≤ ELEM.cq q := by unfold ELEM.cq; omega

theorem three_le_sqrt (h11 : 11 ≤ q) : 3 ≤ Real.sqrt q := by
  have h9 : ((9 : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : 9 ≤ q)
  calc (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast h9)

theorem sq_sqrt_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)

/-- `m₀² · 2√q = p`. -/
theorem m0_sq_mul (h11 : 11 ≤ q) : m0 q p ^ 2 * (2 * Real.sqrt q) = p := by
  have hu := three_le_sqrt h11
  rw [m0, Real.sq_sqrt (by positivity)]
  field_simp

/-- `m₀ ≥ 1` when `p > 4 √q` (proof §6.1, "Distinctness"). -/
theorem one_le_m0 (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) : 1 ≤ m0 q p := by
  have hu := three_le_sqrt h11
  have h := m0_sq_mul (p := p) h11
  have h0 : 0 ≤ m0 q p := Real.sqrt_nonneg _
  by_contra hlt
  have hlt : m0 q p < 1 := lt_of_not_ge hlt
  have h1 : m0 q p ^ 2 < 1 := by nlinarith
  have h2 : (p : ℝ) < 2 * Real.sqrt q := by rw [← h]; nlinarith
  linarith

theorem m0_le_m : m0 q p ≤ mOf q p := Nat.le_ceil _

theorem m_lt_m0_add_one : (mOf q p : ℝ) < m0 q p + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)

theorem one_le_m (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) : (1 : ℝ) ≤ mOf q p :=
  (one_le_m0 h11 hp).trans m0_le_m

/-- `4 N(x + y ω) = (2x + y)² + q y²` for `q ≡ 3 (mod 4)` (proof §2). -/
theorem four_mul_norm (hq : q % 4 = 3) (z : ELEM.OK (ELEM.cq q)) :
    4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + (q : ℤ) * z.im ^ 2 := by
  have hc : (4 * ELEM.cq q : ℤ) = q + 1 := by exact_mod_cast four_mul_cq hq
  rw [norm_eq]
  linear_combination z.im ^ 2 * hc

theorem mem_Zset {z : ELEM.OK (ELEM.cq q)} (hz : z ∈ Zset q p) :
    |(z.im : ℝ)| ≤ mOf q p ∧ |((2 * z.re + z.im : ℤ) : ℝ)| ≤ mOf q p * Real.sqrt q := by
  classical
  simp only [Zset, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
  obtain ⟨⟨a, b⟩, ⟨⟨-, hb1, hb2⟩, hab⟩, rfl⟩ := hz
  refine ⟨?_, hab⟩
  rw [abs_le]
  constructor
  · have : ((-(mOf q p : ℤ) : ℤ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    push_cast at this; simpa using this
  · exact_mod_cast hb2

theorem abs_le_sq {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- **Size** (proof §6.1): `N(z) ≤ m² q / 2 = B²` on `Z`. -/
theorem norm_le_of_mem (hq : q % 4 = 3) {z : ELEM.OK (ELEM.cq q)} (hz : z ∈ Zset q p) :
    ((QuadraticAlgebra.norm z : ℤ) : ℝ) ≤ (mOf q p : ℝ) ^ 2 * q / 2 := by
  obtain ⟨h1, h2⟩ := mem_Zset hz
  have e : (4 * (QuadraticAlgebra.norm z : ℤ) : ℝ) = ((2 * z.re + z.im : ℤ) : ℝ) ^ 2 + q * (z.im : ℝ) ^ 2 := by
    exact_mod_cast four_mul_norm hq z
  have s1 := abs_le_sq h2
  have s2 := abs_le_sq h1
  rw [mul_pow, sq_sqrt_q] at s1
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left s2 hq0]

theorem Bof_sq : Bof q p ^ 2 = (mOf q p : ℝ) ^ 2 * q / 2 := by
  rw [Bof, mul_pow, Real.sq_sqrt (by positivity)]; ring

theorem Bof_nonneg : 0 ≤ Bof q p := by unfold Bof; positivity

/-- `B > 1` (proof §6.1: `B ≥ √(q/2) > 1`). -/
theorem one_lt_Bof (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) : 1 < Bof q p := by
  have hm := one_le_m h11 hp
  have hq : (11 : ℝ) ≤ q := by exact_mod_cast h11
  have h2 := Bof_sq (q := q) (p := p)
  have h0 := Bof_nonneg (q := q) (p := p)
  nlinarith

/-- **Distinctness mod `p`** (proof §6.1): two elements of `Z` congruent mod `p` are equal, when `p > 4 √q`. -/
theorem eq_of_dvd_sub (hq : q % 4 = 3) (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p)
    {z z' : ELEM.OK (ELEM.cq q)} (hz : z ∈ Zset q p) (hz' : z' ∈ Zset q p)
    (h : (p : ELEM.OK (ELEM.cq q)) ∣ z - z') : z = z' := by
  by_contra hne
  obtain ⟨w, hw⟩ := h
  have hw0 : w ≠ 0 := by
    rintro rfl; exact hne (sub_eq_zero.mp (by simpa using hw))
  have hc := one_le_cq hq
  -- lower bound: N(z - z') = p² N(w) ≥ p²
  have hNw : 1 ≤ QuadraticAlgebra.norm w := norm_pos hc hw0
  have hNp : QuadraticAlgebra.norm (p : ELEM.OK (ELEM.cq q)) = (p : ℤ) ^ 2 := by
    rw [norm_eq]; simp
  have hlow : ((p : ℤ) : ℝ) ^ 2 ≤ ((QuadraticAlgebra.norm (z - z') : ℤ) : ℝ) := by
    rw [hw, map_mul, hNp]
    have : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 * QuadraticAlgebra.norm w := by nlinarith
    exact_mod_cast this
  -- upper bound: N(z - z') ≤ 2 m² q
  obtain ⟨a1, a2⟩ := mem_Zset hz
  obtain ⟨b1, b2⟩ := mem_Zset hz'
  set m : ℝ := (mOf q p : ℝ) with hmdef
  set u : ℝ := Real.sqrt q with hudef
  have e : (4 * (QuadraticAlgebra.norm (z - z') : ℤ) : ℝ) =
      (((2 * z.re + z.im : ℤ) : ℝ) - ((2 * z'.re + z'.im : ℤ) : ℝ)) ^ 2 +
        q * ((z.im : ℝ) - (z'.im : ℝ)) ^ 2 := by
    have e0 := four_mul_norm hq (z - z')
    rw [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] at e0
    have := congrArg (fun t : ℤ => (t : ℝ)) e0
    push_cast at this ⊢
    linear_combination this
  have d1 : |((2 * z.re + z.im : ℤ) : ℝ) - ((2 * z'.re + z'.im : ℤ) : ℝ)| ≤ 2 * (m * u) :=
    (abs_sub _ _).trans (by linarith)
  have d2 : |(z.im : ℝ) - (z'.im : ℝ)| ≤ 2 * m :=
    (abs_sub _ _).trans (by linarith)
  have s1 := abs_le_sq d1
  have s2 := abs_le_sq d2
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hu2 : u ^ 2 = q := sq_sqrt_q
  have hup : ((QuadraticAlgebra.norm (z - z') : ℤ) : ℝ) ≤ 2 * m ^ 2 * q := by
    have h2 := mul_le_mul_of_nonneg_left s2 hq0
    have h3 : (2 * (m * u)) ^ 2 = 4 * m ^ 2 * q := by rw [← hu2]; ring
    have h4 : (q : ℝ) * (2 * m) ^ 2 = 4 * m ^ 2 * q := by ring
    linarith
  -- 2 m² q < p², from m ≤ 2 m₀ and m₀² · 2√q = p
  have hm0 : 1 ≤ m0 q p := one_le_m0 h11 hp
  have hmm : m < m0 q p + 1 := m_lt_m0_add_one
  have hm1 : 1 ≤ m := one_le_m h11 hp
  have hsq : m0 q p ^ 2 * (2 * u) = p := m0_sq_mul h11
  have hu3 : 3 ≤ u := three_le_sqrt h11
  have hm2 : m ≤ 2 * m0 q p := by linarith
  have hm4 : m ^ 2 ≤ 4 * m0 q p ^ 2 := by nlinarith
  have hkey : 2 * m ^ 2 * q < (p : ℝ) ^ 2 := by
    have h1 : 2 * m ^ 2 * q ≤ 8 * m0 q p ^ 2 * u ^ 2 := by rw [hu2]; nlinarith
    have h2 : 8 * m0 q p ^ 2 * u ^ 2 = 4 * u * p := by rw [← hsq]; ring
    have hp0 : (0 : ℝ) < p := by linarith
    nlinarith
  push_cast at hlow
  linarith

/-- **Count** (proof §6.1): `Z` has at least `p` elements, for `q ≥ 11` and `p > 4 √q`. For each `|b| ≤ m` the
integers `a = ⌈(-m√q - b)/2⌉ + n`, `n < ⌊m √q⌋`, satisfy `|2a + b| ≤ m √q`. -/
theorem card_Zset (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) : p ≤ (Zset q p).card := by
  classical
  set m := mOf q p with hmdef
  set u : ℝ := Real.sqrt q with hudef
  set X : ℝ := m * u with hX
  set k := ⌊X⌋₊ with hk
  have hu3 : 3 ≤ u := three_le_sqrt h11
  have hm1 : (1 : ℝ) ≤ m := one_le_m h11 hp
  have hX0 : 0 ≤ X := by positivity
  let a0 : ℤ → ℤ := fun b => ⌈(-X - b) / 2⌉
  let f : ℕ × ℤ → ELEM.OK (ELEM.cq q) := fun nb => ⟨a0 nb.2 + nb.1, nb.2⟩
  have hsub : ((Finset.range k ×ˢ Finset.Icc (-(m : ℤ)) m).image f) ⊆ Zset q p := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hz
    obtain ⟨⟨n, b⟩, ⟨hn, hb1, hb2⟩, rfl⟩ := hz
    have ha1 : (-X - b) / 2 ≤ (a0 b : ℝ) := Int.le_ceil _
    have ha2 : (a0 b : ℝ) < (-X - b) / 2 + 1 := Int.ceil_lt_add_one _
    have hnk : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn
    have hkX : (k : ℝ) ≤ X := Nat.floor_le hX0
    have hb1' : -(m : ℝ) ≤ b := by exact_mod_cast hb1
    have hb2' : (b : ℝ) ≤ m := by exact_mod_cast hb2
    have hcond : |((2 * (a0 b + n) + b : ℤ) : ℝ)| ≤ m * u := by
      rw [abs_le]; push_cast; constructor <;> nlinarith
    have hcu : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil _
    have hbox : |((a0 b + n : ℤ) : ℝ)| ≤ (aMax q p : ℝ) := by
      have : |((2 * (a0 b + n) + b : ℤ) : ℝ)| ≤ m * u := hcond
      rw [abs_le] at this ⊢
      simp only [aMax]; push_cast at this ⊢
      have hmu : m * u ≤ m * ⌈u⌉₊ := mul_le_mul_of_nonneg_left hcu (by positivity)
      constructor <;> nlinarith
    simp only [Zset, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(a0 b + n, b), ⟨⟨?_, hb1, hb2⟩, ?_⟩, rfl⟩
    · rw [abs_le] at hbox
      constructor
      · have : ((-aMax q p : ℤ) : ℝ) ≤ ((a0 b + n : ℤ) : ℝ) := by push_cast at hbox ⊢; linarith
        exact_mod_cast this
      · exact_mod_cast hbox.2
    · exact hcond
  have hinj : Set.InjOn f ↑(Finset.range k ×ˢ Finset.Icc (-(m : ℤ)) m) := by
    rintro ⟨n, b⟩ - ⟨n', b'⟩ - h
    have him := congrArg QuadraticAlgebra.im h
    have hre := congrArg QuadraticAlgebra.re h
    simp only [f] at him hre
    subst him
    simp only [add_right_inj, Nat.cast_inj] at hre
    rw [hre]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Int.card_Icc] at hcard
  have e : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [e] at hcard
  have hkX : X - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one X; linarith
  have hsq : m0 q p ^ 2 * (2 * u) = p := m0_sq_mul h11
  have hm0 : m0 q p ≤ (m : ℝ) := m0_le_m
  have hm00 : 0 ≤ m0 q p := Real.sqrt_nonneg _
  have hreal : (p : ℝ) < (k : ℝ) * (2 * m + 1) := by
    have h1 : (X - 1) * (2 * m + 1) ≥ 2 * (m : ℝ) ^ 2 * u := by
      rw [hX]; nlinarith
    have h2 : 2 * (m : ℝ) ^ 2 * u ≥ p := by
      have hmsq : m0 q p ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hm00 hm0 2
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      rw [← hsq]; nlinarith [mul_le_mul_of_nonneg_right hmsq hu0]
    have h3 : (X - 1) * (2 * m + 1) < (k : ℝ) * (2 * m + 1) :=
      mul_lt_mul_of_pos_right hkX (by positivity)
    linarith
  have : p < k * (2 * m + 1) := by exact_mod_cast hreal
  omega

/-- **The points** (proof §6.1): for `q ≡ 3 (mod 4)`, `q ≥ 11` and `p > 4 √q`, `points q p` takes values in `Z` and is
injective. -/
theorem points_spec (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) :
    (∀ i, points q p i ∈ Zset q p) ∧ Function.Injective (points q p) := by
  classical
  have hne : Nonempty (Fin p ↪ Zset q p) :=
    Function.Embedding.nonempty_of_card_le (by simpa using card_Zset h11 hp)
  unfold points
  simp only [hne, ↓reduceDIte]
  exact ⟨fun i => (Classical.choice hne i).2,
    fun i j h => (Classical.choice hne).injective (Subtype.ext h)⟩

/-- The points are pairwise distinct mod `p OK` (proof §6.1, 5.4 (c4)). -/
theorem points_dvd_sub (hq : q % 4 = 3) (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) (i j : Fin p)
    (h : (p : ELEM.OK (ELEM.cq q)) ∣ points q p i - points q p j) : i = j :=
  (points_spec h11 hp).2
    (eq_of_dvd_sub hq h11 hp ((points_spec h11 hp).1 i) ((points_spec h11 hp).1 j) h)

/-- `|z_i| ≤ B` (proof §6.1, "Size"). -/
theorem norm_emb_points_le (hq : q % 4 = 3) (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) (i : Fin p) :
    ‖emb (ELEM.cq q) (one_le_cq hq) (points q p i)‖ ≤ Bof q p := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) Bof_nonneg two_ne_zero, norm_emb_sq, Bof_sq]
  exact norm_le_of_mem hq ((points_spec h11 hp).1 i)

end facts

end HIST1.VD
