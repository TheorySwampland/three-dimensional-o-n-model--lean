module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import Mathlib.Tactic.Positivity

/-! The one-site estimate at any stage of a simultaneous precision
increase. The wall is the actual outer layer of the translated cube.
Its information is measured after the new Gaussian readings to date. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Ramp.Budget.Trial.Substitute (Frame Screen)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open NonGaussian.Threshold (boxSum_pos)
open UniqueCFT.Entropy (cmi)
open Magnetic (old labels)
open LayerBridge.Surface (InRegion)

variable {Λ : Finset Site} {R k n : ℕ} {Z₀ N J₀ ε K : ℝ}

theorem one_point (hν : IsFreeBoundaryState betaChi ν) (hk : (k:ℝ) ≤ ε*n)
    (hK : 0 < K) (hm : Pointwise ν (n+1) K)
    (σ : SpinConfiguration 2) (x : Site) (i : Fin 2)
    (hμ : InRegion betaChi U (volumeLaw betaChi Λ 0 σ)) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hx : 0 < X)
    (hN : 1 ≤ N) (hJ : 0 ≤ J₀) (hz : Z₀/X ≤ 1 / boxSum ν R) (hv : Limited D (Z₀+Z₀))
    (hc : move x (box (R+1)) ⊆ U)
    (hs : Disjoint (P ∪ J) (move x (box (R+1))))
    (ht : ∀ j ∈ A, Disjoint j.2.1 (move x (box R))) :
    let μ := volumeLaw betaChi Λ 0 σ
    let Q := move x (box (R+1)) \ move x (box R)
    cmi (Magnetic.localH μ X U) (old (truth P)) (labels (White.labels J D) A)
      (old (truth Q)) ≤ J₀ →
    let F := fun L => forecast μ X U L D A (coord i x)
    (∫ p, (F (J ∪ P) p - F J p)^2 ∂Magnetic.law μ X A) ≤
      4*(1+K) * (boxSum ν R / ((R:ℝ)+1)^3) * (N^ε * J₀ + 1/N^k) := by
  intro μ Q hq F
  let V := move x (box R)
  have hV : V ⊆ move x (box (R+1)) :=
    map_subset_map.mpr (Pressure.box_succ _)
  have hc' := hV.trans hc
  have h₁ : Disjoint (J ∪ P) (move x (box (R+1))) := by rwa [union_comm]
  have h₂ : Disjoint J (move x (box (R+1))) := h₁.mono_left subset_union_left
  have hQ : Q ⊆ U \ (J ∪ P) := fun z hz =>
    mem_sdiff.mpr ⟨hc (mem_sdiff.mp hz).1,disjoint_right.mp h₁ (mem_sdiff.mp hz).1⟩
  have hQ' : Q ⊆ U \ J :=
    hQ.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  have hD : V ⊆ U \ (J ∪ Q ∪ P) := by
    intro z h
    refine mem_sdiff.mpr ⟨hc' h,?_⟩
    rw [show J ∪ Q ∪ P = J ∪ P ∪ Q by ac_rfl]
    exact fun hh => (mem_union.mp hh).elim (disjoint_right.mp h₁ (hV h))
      (fun hh => (mem_sdiff.mp hh).2 h)
  have hr := (hμ U (Subset.refl _)).window
  have s : Frame μ U P J Q D A :=
    ⟨hμ,hp,⟨hr,hj,hQ',hd,ha⟩,⟨hr,union_subset hj hp,hQ,hd,ha⟩⟩
  let w : Screen U P Q A := {
    V := V
    cover := hc'
    wall := hQ.trans sdiff_subset
    boundary := by
      intro z hz
      by_cases h : z ∈ V
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨neighbor_ball x R hz,h⟩)
    outside := (hs.mono_left subset_union_left).mono_right hV
    split := fun j h => .inr fun _ hh =>
      mem_sdiff.mpr ⟨ha j h hh,disjoint_left.mp (ht j h) hh⟩ }
  have hl : DependsOn (coord i x) (V : Set Site) := by
    intro a b h
    exact congrArg (fun y : Spin 2 => y.val i) (h x (in_cube.mpr (by rw [dist_self]; positivity)))
  have h₃ : Disjoint Q V := sdiff_disjoint
  have h₄ := disjoint_union_left.mpr ⟨h₁.mono_right hV,h₃⟩
  have h₅ := disjoint_union_left.mpr ⟨h₂.mono_right hV,h₃⟩
  have hg : 0 < boxSum ν R / ((R:ℝ)+1)^3 := div_pos (boxSum_pos hν R) (by positivity)
  refine (wall_bound s w hD (Subset.refl V) (coord_cont i x) hl
    (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) ε) hg) X n).trans ?_
  exact cutoff hN hJ hg hK hk hq
    (hm σ x i hr hu s.after.enlarged hd ha hx hz hv hc h₄ ht)
    (hm σ x i hr hu s.before.enlarged hd ha hx hz hv hc h₅ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
