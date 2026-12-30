module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row

/-! Two finite records, with lengths fixed before the thermal row,
control every later choice of remote layer and panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Filter MeasureTheory Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation (Point)
open Recovery (Cut location)
open Recovery.Cell (information)
open Recovery.Block (Generates Contains)
open Recovery.Block.Unit (Rectangular)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open Equator.Plane.Bridge (Config)
open Equator.Arm.Opening.Guard (Flat)
open Equator.Window.Ramp (Panel truth)
open Equator.Contact.Outer.Entry (Estimate)
open UniqueCFT.Entropy (cmi)
open scoped Topology

variable {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {D E : Set (Point 2)} {s d : ℝ}

theorem planar_box_price (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (hD : Rectangular D) (hs : 0 < s)
    (hGap : ∀ x ∈ D, ∀ y ∈ E ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    {T : ℕ → Finset Site} (hFlat : ∀ᶠ n in atTop, Flat (T n)) (hd : 0 < d) :
    ∃ b : ℕ → Cut, Generates D μ b ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let ν := (XY.freeState (β n)).toMeasure
      Measurable[information (location (a n) ⁻¹' D)] (Opening.Block.Distance.sample S z a b j n) ∧
      ∃ K, Joint ν (information (location (a n) ⁻¹' D))
        (information ((location (a n) ⁻¹' E) ∪ ↑(T n))) K ∧
        (∫ q, |K q - project ν (Opening.Block.Distance.sample S z a b j n) K q| ∂ν.prod ν) ≤ d := by
  obtain ⟨b,hb⟩ := Recovery.Block.generates D μ
  let Y (n : ℕ) := (location (a n) ⁻¹' E) ∪ (T n : Set Site)
  have hGap' : ∀ᶠ n in atTop, ∀ x ∈ location (a n) ⁻¹' D, ∀ y ∈ Y n,
      s ≤ (a n).val * ‖x-y‖ := by
    filter_upwards [hFlat] with n hn x hx y hy
    rw [← Recovery.Block.Unit.distance]
    apply hGap _ hx _
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr (by simp [location,hn _ hy])
  obtain ⟨hOne,hG⟩ := Opening.Block.Distance.rectangle hS h hD hb hs hGap'
  have hContains : Contains D a (fun n => location (a n) ⁻¹' D) :=
    fun _ hf => .of_forall fun _ => Set.preimage_mono hf.2
  refine ⟨b,hb,?_⟩
  filter_upwards [hOne.projected hS hG hd,Opening.Block.Distance.local_record hS z hb hContains]
    with j hj hm
  exact hm.and hj

theorem boxes (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hs : 0 < s) (hD : Rectangular D) (hE : Rectangular E)
    (h₁ : ∀ x ∈ D, ∀ y ∈ E ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (h₂ : ∀ x ∈ E, ∀ y ∈ D ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (P Z : ℕ → Finset Site) (hf : ∀ᶠ i in atTop, Flat (P i ∪ Z i)) :
    ∃ (b c : ℕ → Cut) (j k : ℕ), Generates D μ b ∧ Generates E μ c ∧
      ∀ᶠ i in atTop, ∀ (Y : Finset Site), Disjoint Y (P i) → Disjoint Y (Z i) →
        ∀ (x : ℝ) (R : Panel),
        (R.support : Set Site) ⊆ (location (a i) ⁻¹' D) ∪ (location (a i) ⁻¹' E) →
        cmi (Equator.Window.Ramp.White.H (XY.freeState (β i)) x) (truth Y) (truth (Z i) ∪ R.read) (truth (P i)) ≤ d^2/8 →
        Estimate (XY.freeState (β i)) (information (↑(P i ∪ Z i) : Set Site)) (information ↑(Z i)) (information ↑Y)
          (fun σ => (Opening.Block.Distance.sample S z a b j i σ,Opening.Block.Distance.sample S z a c k i σ)) d := by
  let T (i : ℕ) := P i ∪ Z i
  obtain ⟨b,hb,hb'⟩ := planar_box_price (T := T) hS h hD hs h₁ hf hd
  obtain ⟨c,hc,hc'⟩ := planar_box_price (T := T) hS h hE hs h₂ hf hd
  obtain ⟨j,hj⟩ := hb'.exists
  obtain ⟨k,hk⟩ := hc'.exists
  refine ⟨b,c,j,k,hb,hc,?_⟩
  filter_upwards [hj,hk] with i hi hi' Y hYP hYZ x R hr ht
  obtain ⟨hu,K,hK,hk'⟩ := hi
  obtain ⟨hv,H,hH,hh'⟩ := hi'
  exact spin_estimate (Detect.Row.of_band (β i)).free hYP hYZ hr hu hv hK hH hd hd' ht hk' hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
