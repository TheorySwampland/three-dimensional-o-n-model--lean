module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Pose.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Support
public import UniqueCFT.Entropy.Contact.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Rotate the limiting sampling pose back to the original two windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge

open Filter UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (resolvent resolvent_conjugate)
open Equator.Loop.Time
open Light (Index)
open Lower.Contact (test)
open Equator.Contact.Outer
open Surface.Plane (localNet origin realize)
open scoped Topology

variable {β : ℕ → Length.Band} {t : ℕ → ℝ} {ω : ℕ → Circle × ℂ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}
    {P Q X Y : Set ℂ} {θ : Circle}

theorem at_windows (h : Surface.Plane.SeparatedProducts t (realize β hV ht))
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hθ : Tendsto (fun i => (ω i).1) U (𝓝 θ))
    (hP : Sweep.Window P) (hQ : Sweep.Window Q)
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hp : closure P ⊆ X) (hq : closure Q ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    let M := localNet β hV ht
    Products V (Surface.Patch.joint β (test t ω P) (test t ω Q))
      (resolvent (origin β hV ht) (M (rotation θ ⁻¹' X)) (M (rotation θ ⁻¹' Y))) := by
  let e := (rotation θ).toHomeomorph
  have h₁ := pose_at hV ht hω hθ hP hx hp
  have h₂ := pose_at hV ht hω hθ hQ hy hq
  have hx' : IsOpen (rotation θ ⁻¹' X) := hx.preimage (rotation θ).continuous
  have hy' : IsOpen (rotation θ ⁻¹' Y) := hy.preimage (rotation θ).continuous
  have hxb := (rotation θ).isometry.antilipschitzWith.isBounded_preimage hX.bounded
  have hyb := (rotation θ).isometry.antilipschitzWith.isBounded_preimage hY.bounded
  have hd' : Disjoint (closure (e ⁻¹' X)) (closure (e ⁻¹' Y)) := by
    rw [← e.preimage_closure,← e.preimage_closure]
    exact Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha hb
  have hfit : ∀ᶠ p : Index in V, test t ω P p.1 p.2.1 ∪ test t ω Q p.1 p.2.1 ⊆
      Equator.Plane.layer p.2.1 := by
    apply Filter.Eventually.filter_mono hV
    apply Light.eventually_mesh.mpr
    filter_upwards with i
    filter_upwards [Equator.Plane.Limit.eventually_layer (test t ω P i 0 ∪ test t ω Q i 0)] with n hn
    exact .of_forall fun _ => hn
  refine local_products β hV ht h₁ h₂ hfit (h hx' hy' hxb hyb hd' h₁ h₂) ?_
  intro Z hZ
  have hp' : ∀ᶠ j in V, (test t ω P).bits j ⊆ Light.Patch.total j :=
    hfit.mono fun _ hj => Equator.Plane.block_mono le_rfl (Finset.subset_union_left.trans hj)
  obtain ⟨W,hW,_⟩ := Multiply.mem_region.mp (Multiply.region V (test t ω P) hp').one_mem
  rw [← Surface.Plane.realize_observe]
  exact (h hy' hx' hyb hxb hd'.symm h₂ h₁ Z W hZ hW).mem

theorem products (h : Surface.Plane.SeparatedProducts t (realize β hV ht))
    (hr : Sweep.PlanarRigid (origin β hV ht) (localNet β hV ht))
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hθ : Tendsto (fun i => (ω i).1) U (𝓝 θ))
    (hP : Sweep.Window P) (hQ : Sweep.Window Q)
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hp : closure P ⊆ X) (hq : closure Q ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    let M := localNet β hV ht
    Products V (Surface.Patch.joint β (test t ω P) (test t ω Q)) (resolvent (origin β hV ht) (M X) (M Y)) := by
  obtain ⟨w,hw,hM⟩ := hr.rotate θ
  dsimp only
  intro s hs
  have he := resolvent_conjugate w (Surface.Plane.origin_norm β hV ht)
    (localNet β hV ht X) (localNet β hV ht Y) hs
  rw [hw,← hM X hx hX.bounded,← hM Y hy hY.bounded] at he
  rw [← he]
  exact at_windows h hω hθ hP hQ hX hY hx hy hp hq hd s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge
end
