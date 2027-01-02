module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Emission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.GridLaw

/-! The measurement on a finite parent word records the joint likelihood on its entire set of children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Flow.Slot (Mass)
open Placement (Layout)
open Recovery.Local (letter multiply)
open Recovery.Local.Probe (labels)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Full (Child probability)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {n m : ℕ}
    (S : Report.Step F u Δ σ m A Θ)
    (K : Reference.Channel (width m) A)
    {P : Probes n F u} {R : Family → Jet ℂ n}

variable (h : Full.Chart S.η P R) (hr : Initial.Place.Invariant F R)
    (hp : 0 < u) (U : Values n (A → Mass F u))

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

include h hr hp in
theorem word_display (t : Letter.Pattern A) :
    let a := Cylinder.unit F t.1 hp
    let L := Cylinder.layout F t.1 hp S.region.small
    Displays S.η S.protect S.region.small U P (a.val*pitch m 1) (children m S.r t.1)
      (fun z => algebraMap ℝ (Jet ℂ n) (likelihood K S.r 1 z t))
      (multiply n (L.product S.η S.protect S.region.small)
        (fun j => Full.output S K U (labels t j))) := by
  intro a L
  have hd := (GridLaw.pitch_of (F := F) S.grading.lattice 1).scale (a := a)
    (Cylinder.fit t.1 F hp).choose_spec.2.1 (Cylinder.fit t.1 F hp).choose_spec.1
  refine Displays.stack h h hr hp S.region.small hd
    (fun j => zoom_offset m 1 t.1 a.val j) (c₀ := fun _ => pitch m 1)
    (fun _ => rfl) (forest_union m S.r 1 t.1) (fun j => emission K n S.r 1 (labels t j))
    _ (fun j => output_display K h hr S.protect S.region.small hp U (active_grid S)
      S.grading.lattice 0 rfl (labels t j)) ?_
  intro z
  rw [likelihood,map_prod]
  refine Fintype.prod_equiv t.1.equivFin _ _ fun j => ?_
  simp only [labels,placeSite,emission,Equiv.symm_apply_apply,← arrive_at]

include h hr hp in
theorem word_sum [Nonempty A] {law : Letter.Pattern A → Jet ℂ n}
    (hg : GridReads S.η S.protect S.region.small U P law) (t : Letter.Pattern A) :
    pair (P Placement.empty)
      (multiply n ((Cylinder.layout F t.1 hp S.region.small).product S.η
        S.protect S.region.small) (fun j => Full.output S K U (labels t j))) =
      ∑ a : ↥(children m S.r t.1) → A,
        algebraMap ℝ (Jet ℂ n) (factors K t (covers_next m S.r t.1) a) *
          law ⟨_,a⟩ := by
  obtain ⟨C,b,hc,hb,hx⟩ := word_display S K h hr hp U t
  rw [equal_tests hx (Full.exterior_empty _ _),panel,pair_vector]
  refine sum_congr rfl fun z _ => ?_
  have ht := hb (extend z)
  rw [extend_restrict (Subset.refl _)] at ht
  dsimp only at ht
  rw [weight_next] at ht
  exact congrArg₂ (· * ·) ht (hg _ _
    (mul_pos (Cylinder.unit F t.1 hp).property (pitch_pos m 1)) _ hc z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
