module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.MeshReport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.MeshReport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame

/-! The actual retained report and its entire true planar reading
belong to the current finite lattice box. The two off-plane
observation boxes are independent of all three mesh indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset Real StatisticalMechanics Critical QFTInfra.Foundation
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (Flat place_box)
open NonGaussian (betaChi boxSum)
open Plane (place layer)
open Prior.Square (below below_place)
open Window.Ramp (Panel truth)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Recovery.Block.Screen (region)
open Recovery.Block.Unit (Rectangular)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)

theorem retained_on_mesh {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop)
    (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {F X : Set ℂ} (hF : Sweep.Window F) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) {S D : Light.Patch}
    (hfit : ∀ᶠ p in Light.mesh U, test t ω X p.1 p.2.1 ⊆ S p.1 p.2.1 ∧
      S p.1 p.2.1 ∪ D p.1 p.2.1 ⊆ layer p.2.1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∃ (Dpos Dneg : Set (Point 2)) (ℓ H : ℝ),
        0 < ℓ ∧ 0 < H ∧ Rectangular Dpos ∧ Rectangular Dneg ∧
        (∀ y ∈ Dpos, ∀ z ∈ Dneg ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
        (∀ y ∈ Dneg, ∀ z ∈ Dpos ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
        ∀ᶠ p in Light.mesh U,
          let N := exp (t p.1)
          let r := ⌊N/(J:ℝ)⌋₊
          let a : Spacing := ⟨N⁻¹, inv_pos.mpr (exp_pos _)⟩
          let A := (test t ω F p.1 p.2.1).image place
          let B := (D p.1 p.2.1 \ S p.1 p.2.1).image place
          let Z := (S p.1 p.2.1).image place \ A
          let V := region A (800*r)
          V.image below ⊆ S p.1 p.2.1 ∧ V ⊆ box p.2.1 ∧ B ∪ Z ⊆ box p.2.1 ∧ Flat (B ∪ Z) ∧
          ∃ R : Panel, R.Fits V H ∧
            (R.support : Set Site) ⊆ (location a ⁻¹' Dpos) ∪ (location a ⁻¹' Dneg) ∧
            cmi (Window.Ramp.White.table hν (boxSum ν r)).H
              (truth B) (truth Z ∪ R.read) (truth A) ≤ τ := by
  obtain ⟨J₀,hJ₀,hr⟩ := buffered_retained hν hF hX ho hFX hτ
  refine ⟨J₀,hJ₀,fun J hJ => ?_⟩
  obtain ⟨Dpos,Dneg,ℓ,H,hℓ,hH,hpos,hneg,hgapPos,hgapNeg,hrep⟩ := hr J hJ
  refine ⟨Dpos,Dneg,ℓ,H,hℓ,hH,hpos,hneg,hgapPos,hgapNeg,Light.eventually_mesh.mpr ?_⟩
  have hN : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  filter_upwards [hN.eventually hrep,Light.eventually_mesh.mp hfit] with i hi hfi
  let V := region ((test t ω F i 0).image place) (800*⌊exp (t i)/(J:ℝ)⌋₊)
  filter_upwards [eventually_subset_box V,hfi] with n hv hfn
  filter_upwards [hfn] with _ hk
  let e : Site × Site := (![0,-(n:ℤ),-(n:ℤ)], ![0,n,n])
  have he : rect e = (layer n).image place := layer_rect n
  have hS : (S i n).image place ⊆ rect e := by
    rw [he]
    exact image_subset_image (subset_union_left.trans hk.2)
  have hp (x : Site) (hx : x ∈ rect e) : place (below x) = x := by
    rw [he] at hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rw [below_place]
  obtain ⟨hV,hFlat,R,hR,hs,hc⟩ := hi (exp_pos _) (ω i) (hω i) e (S i n) (D i n) hk.1 hS hp
  have hbox : (layer n).image place ⊆ box n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact place_box.mpr hy
  have hB : ((D i n \ S i n).image place) ⊆ box n :=
    (image_subset_image (sdiff_subset.trans (subset_union_right.trans hk.2))).trans hbox
  have hZ : (S i n).image place \ (test t ω F i n).image place ⊆ box n :=
    sdiff_subset.trans ((image_subset_image (subset_union_left.trans hk.2)).trans hbox)
  exact ⟨hV,hv,union_subset hB hZ,hFlat,R,hR,hs,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
