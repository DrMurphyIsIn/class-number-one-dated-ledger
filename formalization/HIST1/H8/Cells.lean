import HIST1.H8.Eval

/-!
# HIST1.H8.Cells: the S2 certificate (Q0-b) replayed in the kernel (proof v3.2, 8.3)

The S2 certificate of record (p1b/out/s2_result.json, md5 2765a6555b5a48fbeecff577ca719a04, script
s2_q0_cert_cb3ac944.py) covers `[g, lambda1] = [680611/65536, 14]` by base cells of width `1/64` with ends
`k/64`, bisected up to depth 10 where a cell is not certified, and certifies (C1)-(C3) on every cell of that suffix.
`cover d ka kb` replays the same rule on `[ka/2^16, kb/2^16]`: a cell passes if `cellOK` certifies it, or if it lies
at or below `g` (outside the suffix), or, at depth `d > 0`, if both halves pass. The base cells are
`[(679936 + 1024 k)/2^16, (679936 + 1024 (k+1))/2^16]`, `k < 232` (`679936/2^16 = 664/64`, `917504/2^16 = 14`).

The only `decide` sites of this module are the Boolean evaluations `chunkOK k0 n = true` and `cellOK cst (lamCell ..) =
true`: integer interval arithmetic, checked by `decide +kernel` (the rational endpoint comparison of KT (4)); every
statement about real numbers is derived from them by `cellOK_sound`.
-/

set_option autoImplicit false

namespace HIST1.H8

/-- `g = 680611/2^16` (S2 of record), as a numerator. -/
def gIdx : ℤ := 680611

/-- The S2 refinement rule on `[ka/2^16, kb/2^16]` with `d` bisections left. -/
def cover : ℕ → ℤ → ℤ → Bool
  | 0, ka, kb => decide (kb ≤ gIdx) || cellOK cst (lamCell ka kb)
  | d + 1, ka, kb => decide (kb ≤ gIdx) || cellOK cst (lamCell ka kb) ||
      (cover d ka ((ka + kb) / 2) && cover d ((ka + kb) / 2) kb)

theorem cover_sound : ∀ (d : ℕ) (ka kb : ℤ), cover d ka kb = true → ∀ lam : ℝ,
    (ka : ℝ) / 65536 ≤ lam → lam ≤ (kb : ℝ) / 65536 → (gIdx : ℝ) / 65536 < lam → Margins lam := by
  intro d
  induction d with
  | zero =>
    intro ka kb h lam h1 h2 hg
    simp only [cover, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exfalso
      have h' : (kb : ℝ) ≤ gIdx := by exact_mod_cast h
      have : (kb : ℝ) / 65536 ≤ (gIdx : ℝ) / 65536 := by gcongr
      linarith
    · exact cellOK_sound (mem_lamCell h1 h2) h
  | succ d ih =>
    intro ka kb h lam h1 h2 hg
    simp only [cover, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | ⟨hl, hr⟩
    · exfalso
      have h' : (kb : ℝ) ≤ gIdx := by exact_mod_cast h
      have : (kb : ℝ) / 65536 ≤ (gIdx : ℝ) / 65536 := by gcongr
      linarith
    · exact cellOK_sound (mem_lamCell h1 h2) h
    · rcases le_total lam ((((ka + kb) / 2 : ℤ) : ℝ) / 65536) with hm | hm
      · exact ih _ _ hl lam h1 hm hg
      · exact ih _ _ hr lam hm h2 hg

/-- Left end of base cell `k` (in units of `2^-16`). -/
def baseLo (k : ℕ) : ℤ := 679936 + 1024 * (k : ℤ)

/-- Base cells `k0, ..., k0 + n - 1` all pass with 10 bisections. -/
def chunkOK (k0 n : ℕ) : Bool :=
  (List.range n).all (fun k => cover 10 (baseLo (k0 + k)) (baseLo (k0 + k + 1)))

theorem cover_of_chunk {k0 n : ℕ} (h : chunkOK k0 n = true) {k : ℕ} (hk1 : k0 ≤ k) (hk2 : k < k0 + n) :
    cover 10 (baseLo k) (baseLo (k + 1)) = true := by
  simp only [chunkOK, List.all_eq_true, List.mem_range] at h
  have := h (k - k0) (by omega)
  rwa [show k0 + (k - k0) = k by omega] at this

set_option maxRecDepth 100000

theorem chunk0 : chunkOK 0 8 = true := by decide +kernel
theorem chunk1 : chunkOK 8 32 = true := by decide +kernel
theorem chunk2 : chunkOK 40 48 = true := by decide +kernel
theorem chunk3 : chunkOK 88 48 = true := by decide +kernel
theorem chunk4 : chunkOK 136 48 = true := by decide +kernel
theorem chunk5 : chunkOK 184 48 = true := by decide +kernel

/-- The leaf `[g, g + 2^-16]` (S2's first certified cell). -/
theorem cell_g : cellOK cst (lamCell 680611 680612) = true := by decide +kernel

theorem cover_base {k : ℕ} (hk : k < 232) : cover 10 (baseLo k) (baseLo (k + 1)) = true := by
  rcases (by omega : k < 8 ∨ (8 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 88) ∨ (88 ≤ k ∧ k < 136) ∨
      (136 ≤ k ∧ k < 184) ∨ (184 ≤ k ∧ k < 232)) with h | h | h | h | h | h
  · exact cover_of_chunk chunk0 (by omega) (by omega)
  · exact cover_of_chunk chunk1 h.1 (by omega)
  · exact cover_of_chunk chunk2 h.1 (by omega)
  · exact cover_of_chunk chunk3 h.1 (by omega)
  · exact cover_of_chunk chunk4 h.1 (by omega)
  · exact cover_of_chunk chunk5 h.1 (by omega)

/-- **(Q0-b)**: (C1), (C2), (C3) hold at every real `lam ∈ [g, 14]`, `g = 680611/65536`. -/
theorem margins_of_mem_Icc {lam : ℝ} (h1 : (680611 : ℝ) / 65536 ≤ lam) (h2 : lam ≤ 14) : Margins lam := by
  rcases le_or_gt lam ((680612 : ℝ) / 65536) with hl | hl
  · exact cellOK_sound (mem_lamCell (by push_cast; exact h1) (by push_cast; exact hl)) cell_g
  · set t : ℝ := (lam * 65536 - 679936) / 1024 with ht
    have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg _ (by norm_num); linarith
    have ht1 : t ≤ 232 := by
      rw [ht, div_le_iff₀ (by norm_num)]
      linarith
    set k : ℕ := min ⌊t⌋₊ 231 with hk
    have hk1 : k < 232 := by omega
    have hkt : (k : ℝ) ≤ t := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le ht0)
    have htk : t ≤ (k : ℝ) + 1 := by
      rcases le_total ⌊t⌋₊ 231 with hm | hm
      · have : k = ⌊t⌋₊ := by rw [hk]; exact min_eq_left hm
        rw [this]
        exact (Nat.lt_floor_add_one t).le
      · have : k = 231 := by rw [hk]; exact min_eq_right hm
        rw [this]
        push_cast
        linarith
    have hc := cover_base hk1
    refine cover_sound 10 _ _ hc lam ?_ ?_ ?_
    · simp only [baseLo]
      push_cast
      rw [ht] at hkt
      rw [div_le_iff₀ (by norm_num)]
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)).mp hkt
      linarith
    · simp only [baseLo]
      push_cast
      rw [ht] at htk
      rw [le_div_iff₀ (by norm_num)]
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1024)).mp htk
      linarith
    · simp only [gIdx]
      push_cast
      linarith

/-! ## The rational endpoint comparison at `Q0 = 32381` -/

/-- `e^g ≤ 32381`, by the upper enclosure of `exp` at `g = 680611/2^16` (S2: `Q0 = 32381`, `log Q0 ≥ g`). -/
theorem exp_g_le : Real.exp ((680611 : ℝ) / 65536) ≤ 32381 := by
  have hm : (680611 : ℤ) * U16 ≤ Wc := by norm_num [U16, Wc]
  have h := le_expHiM hm
  have hd : expHiM (680611 * U16) ≤ 32381 * Sc := by decide +kernel
  have e : (((680611 : ℤ) * U16 : ℤ) : ℝ) / Sc = (680611 : ℝ) / 65536 := by
    have e1 : (Sc : ℝ) = U16 * 65536 := by exact_mod_cast Sc_eq_U16
    have hU : (U16 : ℝ) ≠ 0 := by norm_num [U16]
    rw [e1]
    push_cast
    field_simp
  rw [e] at h
  have hd' : (expHiM (680611 * U16) : ℝ) / Sc ≤ 32381 := by
    rw [div_le_iff₀ Sc_posR]
    exact_mod_cast hd
  linarith

theorem g_le_log {q : ℕ} (hq : 32381 ≤ q) : (680611 : ℝ) / 65536 ≤ Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [Real.le_log_iff_exp_le hq0]
  exact le_trans exp_g_le (by exact_mod_cast hq)

end HIST1.H8
