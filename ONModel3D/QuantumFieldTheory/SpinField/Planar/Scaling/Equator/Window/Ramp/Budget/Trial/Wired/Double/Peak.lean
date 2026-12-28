module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior

/-! A same-site charge estimate at the dyadic records, uniform
in the finite volume, displacement, and set of pinned vertices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Length Thermal.Length.Weak
open Plan.Scale

variable {ν : State} {α C : ℝ} {s d : ℕ}
open Thermal.Length.Weak.Exterior (arm arm_pos rim)
open Thermal.Ring (identify patches)
open Thermal.Ring.Patch (oneRoot)
open Critical (mem_box_norm)
open Stress.Fixed.Construction.WallGate (exteriorPin)

theorem peak (h : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ K : ℕ, 32 ≤ K ∧ ∃ B > (0:ℝ), ∀ j : ℕ, Peak betaChi (j+1) →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (x : ↥(box N)),
      (∀ y ∈ S, (↑(K*(8*2^(j+1)):ℕ):ℝ) ≤ ‖y.val - x.val‖) →
      diagonal (freeGraph betaChi_pos.le (box N)) S x ≤ B * amplitude ν (2^(j+1)) := by
  obtain ⟨P,hP,hp⟩ := exteriorPin ht
  obtain ⟨L,hL,ha⟩ := Thermal.Length.Remote.absorb (by positivity : 0 ≤ 8*arm P^2)
  obtain ⟨D,hD,he⟩ := Exterior.echo_price (le_refl 2) (by norm_num) h.constant hP
  obtain ⟨c,hc,hf⟩ := floor
  let K := max 32 L
  have hK : 32 ≤ K := le_max_left ..
  have h₀ : 0 < patches K := by unfold patches; positivity
  have h₁ := arm_pos hP.le
  refine ⟨K,hK,4*patches K*D*arm P/c,by positivity,?_⟩
  intro j hj N S x hs
  let s := 2^(j+1)
  have hs' : 1 ≤ s := one_le_pow₀ one_le_two
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  obtain ⟨v,hv,hfar⟩ := point j
  have hz : (0:Site) ∈ box (3*s) := mem_box_norm.mpr (by simp)
  have hd := ha betaChi critical.property (j+1) hj 0 hz v hv
  rw [sub_zero] at hd
  have hb : 0 < amplitude ν s := amplitude_pos h.free _
  have hreg := regular h s
  rw [free_unique h.free Threshold.free_at_chi] at hreg
  have hsignal := he critical (j+1) j le_rfl hj hreg v
    (Critical.Cut.box_subset (by omega : 3*s ≤ 6*s) hv) hfar
  obtain ⟨M,hM,hN,hy,hw⟩ := ((eventually_ge_atTop (K*(8*s))).and
    ((eventually_ge_atTop (2*N)).and
      ((Exterior.eventual_floor (β := critical) hP.le hL hs' hd).and
        (hf (j+1) hj v hv)))).exists
  have hsub : box (3*s) ⊆ box M := by
    have := Nat.mul_le_mul_right (8*s) hK
    exact Critical.Cut.box_subset (by omega)
  let o : ↥(box M) := ⟨0,hsub hz⟩
  let y : ↥(box M) := ⟨v,hsub hv⟩
  have hsmall : box (3*s) ⊆ box (2*(8*s)) := Critical.Cut.box_subset (by omega)
  have hr : 1 ≤ 8*s := by omega
  refine (transfer betaChi_pos.le hK hr hM hN S x hs o rfl).trans ?_
  refine shell hp hP.le hβ hK hL (le_max_right _ _) hs' hM hD hb hc o y
    (hsmall hz) (hsmall hv) ?_ (hy o y rfl rfl) (hw o y rfl rfl)
  rw [free_unique h.free Threshold.free_at_chi]
  exact hsignal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
