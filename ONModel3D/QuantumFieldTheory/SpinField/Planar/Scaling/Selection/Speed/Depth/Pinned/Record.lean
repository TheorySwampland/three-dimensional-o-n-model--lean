module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In a free cube the true spins of a smaller cube and of a distant
shell share bounded information when finitely many rectangles of spins
are known. The rectangles may cross the gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian UniqueCFT.Entropy
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube mem_cube)
open Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell
open Relative.Return.Power (Input input_of_origin)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- One moving shell which contains every noisy site. Its first panel is empty. -/
private noncomputable def model {B : ℕ} {m : ℝ} (hm : 1 ≤ m) (y : Site) (σ : Ω) {P Q J : Finset Site}
    (hP : P ⊆ move y (box (2*B))) (hQ : Disjoint Q (move y (box ⌊(8:ℝ)/5*(2*B : ℕ)⌋₊)))
    (hQ' : Q ⊆ move y (box (7*B))) (hJ : J ⊆ move y (box (7*B)))
    (hK : ∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect) :
    Problem 1 1 (1/10) m B where
  y := y
  σ := σ
  q := 2
  unit := .inr rfl
  L := m
  lower := le_rfl
  upper := le_self_pow₀ hm (by decide)
  P := P
  Q := Q
  J := J
  S := (move y (box (7*B))).filter (InBand y (2*B) (5/4) (3/2))
  pin := hP
  out := hQ
  qin := hQ'
  jin := hJ
  rect := hK
  sin := filter_subset _ _
  a := fun _ => 5/4
  b := fun _ => 3/2
  d := fun _ _ => m
  Y := fun u => ⟨(move y (box (7*B))).filter (InBand y (2*B) (5/4) (3/2)),fun _ => u 0 * m⟩
  layout := ⟨fun _ => by norm_num,fun _ => by norm_num,fun _ => by norm_num,fun i j h => by
    have := Subsingleton.elim i j
    omega⟩
  motion := by
    have h₀ : 0 ≤ m := zero_le_one.trans hm
    refine ⟨fun _ _ => rfl,fun u hu z _ => ?_,fun _ _ _ => h₀,fun z hz i hn => ?_,fun i z hz => ?_,
      fun u _ i t _ z _ => ?_⟩
    · have h := mem_cube.mp hu 0
      exact ⟨mul_nonneg h.1 h₀,mul_le_mul_of_nonneg_right h.2 h₀⟩
    · exact (hn (mem_filter.mp hz).2).elim
    · have hb : (0:ℝ) ≤ B := Nat.cast_nonneg B
      have hc : ((2*B : ℕ):ℝ) = 2*B := by push_cast; ring
      obtain ⟨h₁,h₂⟩ := hz
      rw [hc] at h₁ h₂
      have hin : InBand y (2*B) (5/4) (3/2) z := by
        constructor <;> rw [hc] <;> nlinarith only [h₁,h₂,hb]
      refine ⟨mem_filter.mpr ⟨?_,hin⟩,by rw [div_one]⟩
      rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box]
      push_cast
      linarith only [h₂,hb]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [Function.update_self]
      ring

theorem information (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ (y : Site) (σ : Ω) (P Q J : Finset Site),
      P ⊆ move y (box (2*B)) → Disjoint Q (move y (box ⌊(8:ℝ)/5*(2*B : ℕ)⌋₊)) →
      Q ⊆ move y (box (7*B)) → J ⊆ move y (box (7*B)) →
      (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect) →
      Layer.cmi (volumeLaw betaChi (move y (box (20*B))) 0 σ) J P Q ≤ C := by
  obtain ⟨o,_,_,_⟩ := Origin.choose hν zero_lt_one 1 2
  obtain ⟨l,α,_,h⟩ := input_of_origin o 0 (by
    rw [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) o.d.pos.le)
  obtain ⟨C,hC,h⟩ := h 1 zero_lt_one 1 le_rfl (1/10) (by norm_num)
  obtain ⟨m,hm,h₁⟩ := (h.and (eventually_ge_atTop 1)).exists
  have hm₀ : 0 < m := zero_lt_one.trans_le h₁
  refine ⟨C*m^l,by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop 1] with B hB hB' y σ P Q J hP hQ hQ' hJ hK
  let g := model h₁ y σ hP hQ hQ' hJ hK
  let u : Fin 1 → ℝ := fun _ => 0
  have hu : u ∈ cube (Fin 1) := mem_cube.mpr fun _ => ⟨le_rfl,zero_le_one⟩
  have hδ : (0:ℝ) < 1/10 := by norm_num
  have hi := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*m^l)).mp ((hB g).initial u hu)
  have hs : g.seen 0 u = truth J := by
    have he : g.passed 0 = ∅ := filter_eq_empty_iff.mpr fun z hz hh =>
      hh 0 (Nat.zero_le _) (mem_filter.mp hz).2
    rw [Problem.seen,Panel.read,Problem.panel,he,image_empty,union_empty]
    rfl
  have hr := g.in_region (show 0 < B by omega)
  have ho : Q ⊆ g.outer 0 := by
    refine g.end_outer.trans (sdiff_subset_sdiff (Subset.refl _) (ball_mono ?_))
    norm_num [Problem.radius,g,model]
  have hb := (Shell.submodular (g.resamples (show 0 < B by omega)) (boxSum ν B)).cmi_mono
    (A := truth P) (B := truth J) (Subset.refl _) (show truth Q ⊆ truth (g.outer 0) from image_mono Sum.inl ho)
    (truth_disjoint (g.cost_order hδ 0).1)
  have hw : P ⊆ g.W := g.P_local
  have hq : Q ⊆ g.W := hQ'
  have hj : J ⊆ g.W := hJ
  refine le_trans (le_of_eq ?_) (hb.trans ((le_of_eq ?_).trans hi))
  · rw [UniqueCFT.Entropy.cmi,← truth_union,← truth_union,← truth_union,
      spin_entropy hr _ (union_subset hw hj),spin_entropy hr _ (union_subset hj hq),
      spin_entropy hr _ hj,spin_entropy hr _ (union_subset (union_subset hw hj) hq),Layer.cmi,
      union_comm P J,show g.μ = volumeLaw betaChi (move y (box (20*B))) 0 σ from rfl]
    ring
  · rw [Problem.info,hs]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
