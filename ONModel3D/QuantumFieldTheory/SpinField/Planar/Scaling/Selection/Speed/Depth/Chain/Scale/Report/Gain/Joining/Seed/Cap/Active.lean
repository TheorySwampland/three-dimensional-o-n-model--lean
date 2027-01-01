module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Fixed

/-! Starting from the coupled pixel trials, require the two-sheet
pressure computation only on the limiting magnetic field. All
angular restrictions are then valid for the actual calibrated laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

open UniqueCFT.Report (Law)
open Joining.Experiment (Sample)
open Joining.Experiment.Reading (Follow weighted exterior_test exact_outer)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] [Nonempty A]
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {B : Reference.Sensor (Field 2) (Word A m)}
    {hν : IsFreeBoundaryState betaChi ν} {j₀ : ℕ → ℕ}
    {Z : Finset Site} {r : ℕ}
    {w : ↥Z → Word A m → ℝ}

open Joining.Experiment (Pixels Profile)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {τ δ H₀ κ η : ℝ} {n : ℕ} {T : ℕ → Tilt (Word A m)}
    {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {r₀ : Carrier.Tier.Route A (Word A m)}
    (p : ℕ × ℕ → Pixels A) (σ₀ : Ω) (h : ∀ n, (T n).Disk δ H₀) (ht : |τ| < δ)
    (K : ℕ × ℕ → ℕ → Site → Word A m → Law A)
    (y : ∀ i, Profile ν r₀ κ η (D i))


open Carrier Reference
open Reflect.Readout (expect)
variable {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {J : Word A m → Law V} {b : V → A} {G₀ : Balance.Book (Word A m) V}
    (t : Balance.Track A r₀ J b G₀)

open Translation.Placement (install Outer margin)
open Recovery.Layer.Match
open Inversion (cap)
variable {W : Reader (Word A m)} {C : ℝ} {η₀ : RealTest} {c : Spacing}
    {K₀ : ℕ}

open Joining.Experiment.Reading (Whole Coupling)
variable (d : ∀ n, Outer (normalizedLaw Q) W n (s n) (T n).zone)

def Supplied (Q : FieldLaw 2) (Δ : ℝ) (T : ℕ → Tilt (Word A m)) (τ : ℝ)
    (s : ℕ → ℕ) (d : ∀ n, Outer (normalizedLaw Q) W n (s n) (T n).zone)
    (K₀ : ℕ) (C : ℝ) : Prop :=
  ∀ v R, ∀ᶠ n in atTop, Reflected Q Δ (T n) τ (install (d n)) (s n) K₀ v R C

set_option maxHeartbeats 2000000 in
theorem density_of_supplied (hS : IsRawField S) (hΔ : Stress.ConformalLaw Q Δ)
    (hP : Sphere.Positive Q Δ)
    (hf : η₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S η₀)
    (hc : (Meet.Restart.joint hν S η₀ Q c).NeBot) (hm : 0 < m)
    (hμ : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (h₀ : Profile.Boxes ((Pixels.samples p σ₀ h ht s D)) y (((atTop.curry atTop : Filter (ℕ × ℕ))))) (h₁ : Whole ((Pixels.samples p σ₀ h ht s D)) ν r₀.kernel T s)
    (h₂ : Coupling hν S η₀ Q L Δ ((Pixels.samples p σ₀ h ht s D)) y (fun n => install (d n))
      (fun n => (T n).zone ∪ box (s n)))
    (hk : 2 ≤ K₀) (hw : Meet.Restart.Tight W)
    (hr : Supplied Q Δ T τ s d K₀ C) :
    ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).Density t (((atTop.curry atTop : Filter (ℕ × ℕ)))) (2*(max (Square.price K₀ m) C)+12) := by
  have hu : ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).Covers (((atTop.curry atTop : Filter (ℕ × ℕ)))) :=
    Profile.covers (u := Pixels.samples p σ₀ h ht s D) (r := r₀) hν K y (h₀.expands hν K) h₀.chart.central
  intro v l R _
  have hj := eventually_curry_iff.mp (hu v l)
  refine eventually_curry_iff.mpr ?_
  have ha := eventually_curry_iff.mp (hu v (Square.erase K₀ (m+R+1)))
  filter_upwards [ha,h₁,h₂,hr v R,Inversion.margin_at (Square.size (m+R+1)) v,hj]
    with n hn hl hj hpair hx hj₁
  obtain ⟨j,hj,hy,X,I,ρ,π,G,hg,hd⟩ := hj
  filter_upwards [fixed_disk p σ₀ h ht K y t hS hΔ hP hf hQ hc hm hj hμ hg hd hy hl hn hk hw hx hpair l hj₁] with i hi
  intro _
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! Identify the reflected exterior with the active gas in the
original finite support. The private padding contributes exactly
one, even when part of the deletion meets it. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

open UniqueCFT.Report (Law)
open Joining.Experiment (Sample)
open Joining.Experiment.Reading (Follow weighted exterior_test exact_outer)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] [Nonempty A]
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {B : Reference.Sensor (Field 2) (Word A m)}
    {hν : IsFreeBoundaryState betaChi ν} {j₀ : ℕ → ℕ}
    {Z : Finset Site} {r : ℕ}
    {w : ↥Z → Word A m → ℝ}

open Joining.Experiment (Pixels Profile)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {τ δ H₀ κ η : ℝ} {n : ℕ} {T : ℕ → Tilt (Word A m)}
    {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {r₀ : Carrier.Tier.Route A (Word A m)}
    (p : ℕ × ℕ → Pixels A) (σ₀ : Ω) (h : ∀ n, (T n).Disk δ H₀) (ht : |τ| < δ)
    (K : ℕ × ℕ → ℕ → Site → Word A m → Law A)
    (y : ∀ i, Profile ν r₀ κ η (D i))


open Carrier Reference
open Reflect.Readout (expect)
variable {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {J : Word A m → Law V} {b : V → A} {G₀ : Balance.Book (Word A m) V}
    (t : Balance.Track A r₀ J b G₀)

open Translation.Placement (install Outer margin)
open Recovery.Layer.Match
open Inversion (cap)
variable {W : Reader (Word A m)} {C : ℝ} {η₀ : RealTest} {c : Spacing}
    {K₀ : ℕ}

open Joining.Experiment.Reading (Whole Coupling)
variable (d : ∀ n, Outer (normalizedLaw Q) W n (s n) (T n).zone)

def active (T : Tilt (Word A m)) (τ : ℝ) (B : Reference.Sensor (Field 2) (Word A m))
    (v : Site) (r : ℕ) (ω : Field 2) :=
  ∏ z ∈ T.zone \ StatisticalMechanics.move v (box r),
    (B.read ω z).mean (fun x => (1 + T.u z x τ).re)

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem active_weight (hv : ∀ i ∈ box r, v+i ∈ (((T n).zone ∪ box (s n)))) (ω : Field 2) :
    weighted B (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) 1 ω = active (T n) τ B v r ω := by
  let F := fun z => (B.read ω z).mean (fun x => (1 + (T n).u z x τ).re)
  let I := (Extract.outside (position hv)).image Subtype.val
  have hs : (T n).zone \ StatisticalMechanics.move v (box r) ⊆ I := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    refine mem_image.mpr ⟨⟨z,mem_union_left _ hz⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    have hk : v+j.val = z := congrArg Subtype.val he
    exact hn (hk ▸ (mem_move v j.val).mpr j.property)
  rw [weighted,div_one]
  refine Eq.trans (prod_image (f := F) (s := Extract.outside (position hv))
    Subtype.val_injective.injOn).symm (prod_subset hs ?_).symm
  intro z hz hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have ho : j.val ∉ (T n).zone := by
    intro h
    refine hn (mem_sdiff.mpr ⟨h,?_⟩)
    intro he
    have hx : j.val-v ∈ box r :=
      (mem_move v _).mp (by rwa [add_sub_cancel])
    exact (mem_sdiff.mp hj).2 (mem_image.mpr
      ⟨⟨_,hx⟩,mem_univ _,Subtype.ext (add_sub_cancel _ _)⟩)
  simp [F,(T n).off _ ho,Law.mean_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
