module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.EmptyRetained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit

/-! The follow-up ring records are the actual differences of the
inner and outer samples on the same original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset Real StatisticalMechanics Critical QFTInfra.Foundation
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (Flat)
open NonGaussian (betaChi boxSum)
open Plane (place)
open Prior.Square (below)
open Window.Ramp (Panel truth)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Recovery.Block.Screen (region)
open Recovery.Block.Unit (Rectangular)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)

theorem test_sdiff {P F : Set ℂ} (hP : Sweep.Window P) (hF : Sweep.Window F)
    (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (i n : ℕ) :
    test t ω (P \ F) i n = test t ω P i n \ test t ω F i n := by
  have hN := exp_pos (t i)
  have h : magnify (exp (t i)) (P \ F) = magnify (exp (t i)) P \ magnify (exp (t i)) F :=
    Set.image_sdiff (smul_right_injective ℂ hN.ne') P F
  unfold test
  rw [h,sites_sdiff (hP.magnify hN).bounded (hF.magnify hN).bounded]

theorem rings_retained_on_mesh {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop)
    (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {P Q F G X : Set ℂ} (hP : Sweep.Window P) (hQ : Sweep.Window Q) (hF : Sweep.Window F)
    (hG : Sweep.Window G) (hX : Sweep.Window X) (ho : IsOpen X)
    (hPX : closure P ⊆ X) (hXQ : Disjoint X Q) {τ : ℝ} (hτ : 0 < τ) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∃ (Dpos Dneg : Set (Point 2)) (ℓ H : ℝ),
        0 < ℓ ∧ 0 < H ∧ Rectangular Dpos ∧ Rectangular Dneg ∧
        (∀ y ∈ Dpos, ∀ z ∈ Dneg ∪ {x : Point 2 | x 0=0}, ℓ ≤ dist y z) ∧
        (∀ y ∈ Dneg, ∀ z ∈ Dpos ∪ {x : Point 2 | x 0=0}, ℓ ≤ dist y z) ∧
        ∀ᶠ p in Light.mesh U,
          let N := exp (t p.1)
          let r := ⌊N/(J:ℝ)⌋₊
          let a : Spacing := ⟨N⁻¹, inv_pos.mpr (exp_pos _)⟩
          let A := (test t ω P p.1 p.2.1 \ test t ω F p.1 p.2.1).image place
          let B := (test t ω Q p.1 p.2.1 \ test t ω G p.1 p.2.1).image place
          let V := region A (800*r)
          V.image below ⊆ test t ω X p.1 p.2.1 ∧ V ⊆ box p.2.1 ∧ B ⊆ box p.2.1 ∧ Disjoint V B ∧ Flat B ∧
          ∃ R : Panel, R.Fits V H ∧
            (R.support : Set Site) ⊆ (location a ⁻¹' Dpos) ∪ (location a ⁻¹' Dneg) ∧
            cmi (Window.Ramp.White.table hν (boxSum ν r)).H (truth B) R.read (truth A) ≤ τ := by
  obtain ⟨J₀,hJ₀,hr⟩ := empty_retained hν (hP.sdiff hF) (hQ.sdiff hG) hX ho
    ((closure_mono Set.sdiff_subset).trans hPX) (hXQ.mono_right Set.sdiff_subset) hτ
  refine ⟨J₀,hJ₀,fun J hJ => ?_⟩
  obtain ⟨Dpos,Dneg,ℓ,H,hℓ,hH,hpos,hneg,hgapPos,hgapNeg,hrep⟩ := hr J hJ
  refine ⟨Dpos,Dneg,ℓ,H,hℓ,hH,hpos,hneg,hgapPos,hgapNeg,Light.eventually_mesh.mpr ?_⟩
  have hN : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  filter_upwards [hN.eventually hrep] with i hi
  let V := region ((test t ω (P \ F) i 0).image place) (800*⌊exp (t i)/(J:ℝ)⌋₊)
  let B := (test t ω (Q \ G) i 0).image place
  filter_upwards [eventually_subset_box V,eventually_subset_box B] with n hv hb
  refine Eventually.of_forall fun _ => ?_
  obtain ⟨hV,hd,hFlat,R,hR,hs,hc⟩ := hi (exp_pos _) (ω i) (hω i)
  rw [← test_sdiff hP hF t ω i n,← test_sdiff hQ hG t ω i n]
  exact ⟨hV,hv,hb,hd,hFlat,R,hR,hs,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
