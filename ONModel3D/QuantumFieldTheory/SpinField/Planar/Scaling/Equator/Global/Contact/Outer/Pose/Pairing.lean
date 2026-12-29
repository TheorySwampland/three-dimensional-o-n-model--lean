module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Support
public import UniqueCFT.Entropy.Contact.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Compactly supported lattice products are tested in the frame of
their limiting angle. Covariance returns the resolvent in the original frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter MeasureTheory Critical StatisticalMechanics UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (resolvent resolvent_conjugate)
open NonGaussian (betaChi)
open Plane.Bridge (Config)
open Loop.Time
open Loop.Time.Light (Index Patch)
open Loop.Time.Light.Plane (At localNet origin realize observe)
open Loop.Time.Lower.Contact (test)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {t : ℕ → ℝ} {ω : ℕ → Circle × ℂ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)

def SeparatedProducts : Prop :=
  ∀ {D E : Set ℂ}, IsOpen D → IsOpen E → Bornology.IsBounded D → Bornology.IsBounded E →
    Disjoint (closure D) (closure E) →
    ∀ {p q : Patch}, At V t D p → At V t E q → ∀ X Y,
      Light.Wave.On V p X → Light.Wave.On V q Y →
      Multiply.Local (realize hν hV ht) (localNet hν hV ht D)
        (Light.Ultra.operator V Y) (Light.Ultra.operator V X)

variable {hν hV ht} {P Q X Y : Set ℂ} {θ : Circle}

theorem SeparatedProducts.at_windows (h : SeparatedProducts hν hV ht)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hθ : Tendsto (fun i => (ω i).1) U (𝓝 θ))
    (hP : Sweep.Window P) (hQ : Sweep.Window Q)
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hp : closure P ⊆ X) (hq : closure Q ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    let M := localNet hν hV ht
    Products V ((test t ω P).joint (test t ω Q))
      (resolvent (origin hν hV ht) (M (rotation θ ⁻¹' X)) (M (rotation θ ⁻¹' Y))) := by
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
      Plane.layer p.2.1 := by
    apply Filter.Eventually.filter_mono hV
    apply Light.eventually_mesh.mpr
    filter_upwards with i
    filter_upwards [Plane.Limit.eventually_layer (test t ω P i 0 ∪ test t ω Q i 0)] with n hn
    exact .of_forall fun _ => hn
  refine Products.of_local hν hV ht h₁ h₂ hfit (h hx' hy' hxb hyb hd' h₁ h₂) ?_
  intro Z hZ
  have hp' : ∀ᶠ j in V, (test t ω P).bits j ⊆ Patch.total j :=
    hfit.mono fun _ hj => Plane.block_mono le_rfl (Finset.subset_union_left.trans hj)
  obtain ⟨W,hW,_⟩ := Multiply.mem_region.mp (Multiply.region V (test t ω P) hp').one_mem
  rw [← Light.Plane.realize_observe]
  exact (h hy' hx' hyb hxb hd'.symm h₂ h₁ Z W hZ hW).mem

theorem SeparatedProducts.products (h : SeparatedProducts hν hV ht)
    (hr : Sweep.PlanarRigid (origin hν hV ht) (localNet hν hV ht))
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hθ : Tendsto (fun i => (ω i).1) U (𝓝 θ))
    (hP : Sweep.Window P) (hQ : Sweep.Window Q)
    (hX : Sweep.Window X) (hY : Sweep.Window Y) (hx : IsOpen X) (hy : IsOpen Y)
    (hp : closure P ⊆ X) (hq : closure Q ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    let M := localNet hν hV ht
    Products V ((test t ω P).joint (test t ω Q)) (resolvent (origin hν hV ht) (M X) (M Y)) := by
  obtain ⟨w,hw,hM⟩ := hr.rotate θ
  dsimp only
  intro s hs
  have he := resolvent_conjugate w (Light.Plane.origin_norm hν hV ht)
    (localNet hν hV ht X) (localNet hν hV ht Y) hs
  rw [hw,← hM X hx hX.bounded,← hM Y hy hY.bounded] at he
  rw [← he]
  exact h.at_windows hω hθ hP hQ hX hY hx hy hp hq hd s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
