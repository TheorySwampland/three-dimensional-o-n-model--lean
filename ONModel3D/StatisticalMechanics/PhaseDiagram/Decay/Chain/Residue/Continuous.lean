module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Axial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Echo

/-! The pairing of two residues is continuous in the displacement near a displacement
along a coordinate axis, uniformly at large radii. A transverse step is a face diagonal step
followed by a step along the axis, item 10 of the survey, second step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε K : ℝ} {p q : Space} {R L : ℕ}

/-- The word of the opposite residue. -/
def coWord (L : ℕ) (ε : ℝ) (q : Space) (R : ℕ) : List Atom :=
  [.wave true (shell L ε q R),.pole false (corner R q)]

/-- The translation of the sites. -/
def shiftPerm (d : Site) : Equiv.Perm Site := Equiv.addLeft d

/-- The lattice displacement which moves `q` to `q'`. -/
def offset (R : ℕ) (q q' : Space) : Site := corner R q' - corner R q

theorem offset_apply (R : ℕ) (hR : 1 ≤ R) (q q' : Space) (l : Fin 3) :
    |(offset R q q' l : ℝ) - R * (q' l - q l)| ≤ 4 := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 (u : Space) : |(corner R u l : ℝ) - R * u l| ≤ 2 := by
    have h2 := (Tensor.abs_apply_le _ l).trans (norm_corner_le hR u)
    rw [PiLp.sub_apply,Tensor.point_apply,show (corner R u l : ℝ) / R - u l =
      ((corner R u l : ℝ) - R * u l) / R by field_simp,abs_div,Nat.abs_cast] at h2
    exact (div_le_div_iff_of_pos_right hR').mp h2
  have h3 := abs_le.mp (h1 q)
  have h4 := abs_le.mp (h1 q')
  rw [offset,Pi.sub_apply,Int.cast_sub,abs_le]
  constructor <;> linarith

theorem shift_carries (hR : 1 ≤ R) (q q' : Space) :
    Carries R (shiftPerm (offset R q q')) q q' := by
  intro x
  have h1 : point R (shiftPerm (offset R q q') x) - q' - (point R x - q) =
      (point R (corner R q') - q') - (point R (corner R q) - q) := by
    ext l
    simp only [shiftPerm,Equiv.coe_addLeft,offset,PiLp.sub_apply,Tensor.point_apply,Pi.add_apply,
      Pi.sub_apply]
    push_cast
    ring
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ 2 / (R:ℝ) + 2 / R := add_le_add (norm_corner_le hR q') (norm_corner_le hR q)
    _ = 4 / R := by ring

theorem coWord_push (L : ℕ) (ε : ℝ) (q q' : Space) (R : ℕ) :
    (coWord L ε q R).map (Atom.push (offset R q q' + ·)) =
      [.wave true ((shell L ε q R).mapDomain (shiftPerm (offset R q q'))),
        .pole false (corner R q')] := by
  simp [coWord,Atom.push,offset,shiftPerm]

/-- The labels near a point stay close to it. -/
theorem close_pair (hε : 0 < ε) (hR : 16 / ε ≤ R) (hR1 : 1 ≤ R) (q : Space) (L : ℕ) (s s' : Bool) :
    Close R (2 * ε) q [.wave s (shell L ε q R),.pole s' (corner R q)] := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have h16 : 2 / (R:ℝ) ≤ 2 * ε := by
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ hε] at hR
    linarith
  intro d hd x hx l
  have h1 : ‖point R x - q‖ ≤ 2 * ε := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · linarith [(well_region hε q (sample_support hx).2).2]
    · rw [Finset.mem_singleton.mp hx]
      exact (norm_corner_le hR1 q).trans h16
  have h2 := (Tensor.abs_apply_le _ l).trans h1
  rw [PiLp.sub_apply,Tensor.point_apply,show (x l : ℝ) / R - q l = ((x l : ℝ) - R * q l) / R by
    field_simp,abs_div,Nat.abs_cast,div_le_iff₀ hR'] at h2
  exact h2

theorem Close.push {ρ ρ' : ℝ} {W : List Atom} (h : Close R ρ q W) {d : Site}
    (hd : ∀ l, |(d l : ℝ)| ≤ ρ' * R) : Close R (ρ + ρ') q (W.map (Atom.push (d + ·))) := by
  intro b hb x hx l
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  obtain ⟨y,hy,rfl⟩ := region_push hx
  have h1 := h b' hb' y hy l
  rw [Pi.add_apply,Int.cast_add,show (d l : ℝ) + y l - R * q l = d l + (y l - R * q l) by ring]
  exact (abs_add_le _ _).trans (by linarith [hd l])

theorem Close.mono {ρ ρ' : ℝ} {W : List Atom} (h : Close R ρ q W) (hρ : ρ ≤ ρ') :
    Close R ρ' q W := fun d hd x hx l => (h d hd x hx l).trans (by gcongr)

/-- A lattice shift of the second word by at most `κ` in every coordinate. -/
theorem word_continuous (hb : Bounded i j ν) (h : Threshold.BoundaryState β ν) (n : ℕ) {δ D : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D) (K : ℝ) {a : Fin 3} (hpq : ∀ l, l ≠ a → p l = q l) (hne : p a ≠ q a)
    (hpD : ∀ l, |p l| ≤ D / 2) (hqD : ∀ l, |q l| ≤ D / 2) :
    ∃ (M : ℝ) (R₀ : ℕ), 0 < M ∧ ∀ R ≥ R₀, ∀ (V W : List Atom) (d : Site) (κ : ℝ), V.length ≤ n →
      W.length ≤ n → Spread δ D K R V → Spread δ D K R W → Close R (|q a - p a| / 32) p V →
        Close R (|q a - p a| / 32) q W → 0 ≤ κ → κ ≤ |q a - p a| / 128 →
          (∀ l, |(d l : ℝ)| ≤ κ * R) →
          |mean i j ν R (V ++ W.map (Atom.push (d + ·))) - mean i j ν R (V ++ W)| ≤ M * κ := by
  set t := |q a - p a| with hta
  have ht : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hDt : D ≤ D + t := by linarith
  obtain ⟨M,R₀,hM,h1⟩ := axial_step hb h n hδ (by positivity : 0 ≤ D + t) K hpq ht hta.symm
    (fun l => (hpD l).trans (by linarith)) fun l => (hqD l).trans (by linarith)
  refine ⟨5 * M,max R₀ 1,by positivity,fun R hR V W d κ hV hW hVs hWs hVp hWq hκ hκt hd => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hκR : 0 ≤ κ * R := by positivity
  have htR : κ * R ≤ t / 128 * R := by gcongr
  have key (m : Normal) (c : Fin 3 → ℝ) (hc : ∀ x : Site, (m.ht x : ℝ) = ∑ l, c l * x l)
      (hc2 : ∑ l, |c l| ≤ 2) (hca : 1 ≤ c a) (e : Site) (s : ℤ)
      (he : ∀ l, |(e l : ℝ)| ≤ 2 * (κ * R)) (hs : |(s:ℝ)| ≤ 3 * (κ * R)) :
      |mean i j ν R (V ++ W.map (Atom.push ((s • m.v + e) + ·))) -
        mean i j ν R (V ++ W.map (Atom.push (e + ·)))| ≤ 3 * M * κ ∧
      (|(s:ℝ)| ≤ κ * R → |mean i j ν R (V ++ W.map (Atom.push ((s • m.v + e) + ·))) -
        mean i j ν R (V ++ W.map (Atom.push (e + ·)))| ≤ M * κ) := by
    have h2 := h1 R ((le_max_left _ _).trans hR) m c hc hc2 hca V (W.map (Atom.push (e + ·))) s hV
      (by simpa using hW) (hVs.mono le_rfl hDt)
      (hWs.move (Λ := D + t) fun b hb x hx => by
        have h3 := (hWs.bounded b hb).2 x hx
        have h4 : ‖e‖ ≤ t * R := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => by
          rw [Int.norm_eq_abs]
          linarith [he l,mul_pos ht hR']
        exact (norm_add_le e x).trans (by linarith)) (hVp.mono (by linarith))
      ((hWq.push (ρ' := t / 32) fun l => by linarith [he l]).mono (by linarith)) (by linarith)
    rw [push_push] at h2
    refine ⟨h2.trans ?_,fun hs' => h2.trans ?_⟩
    · rw [mul_comm 3 M,mul_assoc]
      gcongr
      rw [div_le_iff₀ hR']
      linarith
    · gcongr
      rwa [div_le_iff₀ hR']
  obtain ⟨b,hba⟩ : ∃ b : Fin 3, b ≠ a := exists_ne a
  obtain ⟨c,hca,hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    have h2 : ∀ a b : Fin 3, b ≠ a → ∃ c, c ≠ a ∧ c ≠ b := by decide
    exact h2 a b hba
  have hsum (f : Fin 3 → ℝ) : ∑ l, f l = f a + f b + f c := by
    have h3 : (Finset.univ : Finset (Fin 3)) = {a,b,c} := by
      revert hba hca hcb
      clear * -
      revert a b c
      decide
    rw [h3,Finset.sum_insert (by simp [hba.symm,hca.symm]),Finset.sum_insert (by simp [hcb.symm]),
      Finset.sum_singleton,add_assoc]
  have hdiag (l : Fin 3) (hla : a ≠ l) (hl : l = b ∨ l = c) (e : Site) (s : ℤ) :=
    key (Normal.diag a l hla 1 (.inl rfl)) (fun r => if r = a ∨ r = l then 1 else 0) (fun x => by
      rw [Normal.diag_ht,hsum]
      rcases hl with rfl | rfl <;> simp [hba,hca,hcb,hcb.symm]) (by
      rw [hsum]
      rcases hl with rfl | rfl <;> simp [hba,hca,hcb,hcb.symm] <;> norm_num) (by simp) e s
  have h3 := (hdiag b hba.symm (.inl rfl) 0 (d b) (by simpa using hκR)
    ((hd b).trans (by linarith))).2 (hd b)
  rw [add_zero,push_zero] at h3
  have h4 := (hdiag c hca.symm (.inr rfl) (d b • (Normal.diag a b hba.symm 1 (.inl rfl)).v) (d c)
    (fun l => by
      have : |((d b • (Normal.diag a b hba.symm 1 (.inl rfl)).v) l : ℝ)| ≤ |(d b : ℝ)| := by
        rcases eq_or_ne l a with rfl | hla
        · simp [hba.symm]
        · rcases eq_or_ne l b with rfl | hlb
          · simp [hba]
          · simp [hla,hlb]
      linarith [hd b]) ((hd c).trans (by linarith))).2 (hd c)
  have h5 := (key (Normal.axis a) (fun r => if r = a then 2 else 0) (fun x => by simp)
    (by rw [hsum]; simp [hba,hca]) (by simp)
    (d c • (Normal.diag a c hca.symm 1 (.inl rfl)).v +
      d b • (Normal.diag a b hba.symm 1 (.inl rfl)).v) (d a - d b - d c) (fun l => by
      have : |((d c • (Normal.diag a c hca.symm 1 (.inl rfl)).v +
          d b • (Normal.diag a b hba.symm 1 (.inl rfl)).v) l : ℝ)| ≤ |(d c : ℝ)| + |(d b : ℝ)| := by
        rcases eq_or_ne l a with rfl | hla
        · simpa [hba.symm,hca.symm] using abs_add_le (d c : ℝ) (d b)
        · rcases eq_or_ne l b with rfl | hlb
          · simp [hba,hcb.symm]
          · rcases eq_or_ne l c with rfl | hlc
            · simp [hca,hcb]
            · simp [hla,hlb,hlc]
              positivity
      linarith [hd b,hd c]) (by
      push_cast
      have h6 := abs_sub ((d a : ℝ) - d b) (d c)
      have h7 := abs_sub (d a : ℝ) (d b)
      linarith [hd a,hd b,hd c])).1
  have h6 : (d a - d b - d c) • (Normal.axis a).v + (d c • (Normal.diag a c hca.symm 1 (.inl rfl)).v +
      d b • (Normal.diag a b hba.symm 1 (.inl rfl)).v) = d := by
    funext l
    have hl : l = a ∨ l = b ∨ l = c := by
      have h7 : ∀ a b c l : Fin 3, b ≠ a → c ≠ a → c ≠ b → l = a ∨ l = b ∨ l = c := by decide
      exact h7 a b c l hba hca hcb
    rcases hl with rfl | rfl | rfl
    · simp [hba.symm,hca.symm]
      ring
    · simp [hba,hcb.symm]
    · simp [hca,hcb]
  rw [h6] at h5
  have h7 := abs_sub_le (mean i j ν R (V ++ W.map (Atom.push (d + ·)))) _ (mean i j ν R (V ++ W))
    |>.trans (add_le_add h5 ((abs_sub_le _ _ _).trans (add_le_add h4 h3)))
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
