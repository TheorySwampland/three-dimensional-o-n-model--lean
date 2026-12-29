module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
import Mathlib.Tactic.FieldSimp

/-! A change of the unit of precision. The labels are renamed so that every
reading keeps its law, and all the entropies of the table are preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Window
open Window.Ramp (Panel Label truth)
open Window.Ramp.Dual (Uses Test cost Bounded)
open Window.Ramp.White
open Window.Bridge (panelUnit)
open UniqueCFT.Entropy (cmi)

variable {ν : Ramp.Channel.State} {X Z : ℝ}

/-- The same precision written in the unit Z instead of X. -/
def convert (X Z : ℝ) (j : Tag) : Tag := (j.1,j.2 / X * Z)

def name (X Z : ℝ) : Label → Label := Sum.map id (convert X Z)

/-- Read each noise coordinate at the renamed label. -/
def pull (X Z : ℝ) (p : Sample) : Sample := (p.1,fun j => p.2 (convert X Z j))

theorem convert_convert (hx : X ≠ 0) (hz : Z ≠ 0) (j : Tag) :
    convert Z X (convert X Z j) = j := by
  refine Prod.ext rfl ?_
  change j.2 / X * Z / Z * X = j.2
  field_simp

theorem name_name (hx : X ≠ 0) (hz : Z ≠ 0) (i : Label) : name Z X (name X Z i) = i := by
  rcases i with i|j
  · rfl
  exact congrArg Sum.inr (convert_convert hx hz j)

theorem name_injective (hx : X ≠ 0) (hz : Z ≠ 0) : Function.Injective (name X Z) :=
  Function.LeftInverse.injective (name_name hx hz)

theorem noise_convert (hx : X ≠ 0) (hz : Z ≠ 0) :
    MeasurePreserving (fun z : Tag → Ramp.Channel.Vector => fun j => z (convert X Z j))
      noise noise := by
  classical
  let f := fun z : Tag → Ramp.Channel.Vector => fun j => z (convert X Z j)
  have hm : Measurable f := Measurable.of_eval fun j => measurable_pi_apply (convert X Z j)
  refine ⟨hm,?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  have he : f ⁻¹' Set.pi (s : Set Tag) t =
      Set.pi (↑(s.image (convert X Z)) : Set Tag) (fun j => t (convert Z X j)) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro h _ ⟨j,hj,rfl⟩
      rw [convert_convert hx hz]
      exact h j hj
    intro h j hj
    have hh := h _ ⟨j,hj,rfl⟩
    rwa [convert_convert hx hz] at hh
  rw [Measure.map_apply hm (.pi s.countable_toSet fun j _ => ht j),he,
    Measure.infinitePi_pi _ (fun j _ => ht _),
    prod_image (Function.LeftInverse.injective (convert_convert hx hz)).injOn]
  exact prod_congr rfl fun j _ => by rw [convert_convert hx hz]

theorem signal_convert (hz : Z ≠ 0) (j : Tag) (σ : Ramp.Channel.Field) :
    signal Z (convert X Z j) σ = signal X j σ := by
  unfold signal
  rw [show (convert X Z j).2 / Z = j.2 / X from mul_div_cancel_right₀ _ hz]
  rfl

theorem base_pull (hx : X ≠ 0) (hz : Z ≠ 0) : MeasurePreserving (pull X Z) base base :=
  (MeasurePreserving.id spins).prod (noise_convert hx hz)

theorem law_pull (ν : Ramp.Channel.State) (hx : X ≠ 0) (hz : Z ≠ 0) :
    MeasurePreserving (pull X Z) (Ramp.White.law ν Z) (Ramp.White.law ν X) := by
  have h : MeasurePreserving (pull X Z) (ν.toMeasure.prod noise) (ν.toMeasure.prod noise) :=
    (MeasurePreserving.id ν.toMeasure).prod (noise_convert hx hz)
  have he : pull X Z ∘ record Z = record X ∘ pull X Z := by
    funext p
    refine Prod.ext rfl (funext fun j => ?_)
    change signal Z (convert X Z j) p.1 + p.2 (convert X Z j) =
      signal X j p.1 + p.2 (convert X Z j)
    rw [signal_convert hz]
  refine ⟨h.measurable,?_⟩
  rw [Ramp.White.law,Measure.map_map h.measurable (measurable_record Z),he,
    ← Measure.map_map (measurable_record X) h.measurable,h.map_eq]
  rfl

theorem uses_pull {D : Finset Label} {f : Sample → ℝ} (h : Uses same D f) :
    Uses same (D.image (name X Z)) (f ∘ pull X Z) := by
  intro x y he
  refine h _ _ fun i hi => ?_
  have hh := he _ (mem_image_of_mem (name X Z) hi)
  rcases i with i|j <;> exact hh

theorem cost_le_name (hν : IsFreeBoundaryState betaChi ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (D : Finset Label) :
    cost same base (Ramp.White.law ν X) D ≤ cost same base (Ramp.White.law ν Z) (D.image (name X Z)) := by
  refine Ramp.Dual.cost_le fun u hu => ?_
  have hb := base_pull hx hz
  have hl := law_pull ν hx hz
  refine le_of_eq_of_le ?_ ((bounded hν Z).le_cost (u := u.pull (pull X Z) hb.measurable)
    (uses_pull hu))
  unfold Test.value Test.logMean
  congr 1
  · rw [← hl.map_eq]
    exact integral_map hl.measurable.aemeasurable u.meas.aestronglyMeasurable
  congr 1
  nth_rewrite 1 [← hb.map_eq]
  exact integral_map hb.measurable.aemeasurable u.meas.exp.aestronglyMeasurable

theorem cost_name (hν : IsFreeBoundaryState betaChi ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (D : Finset Label) :
    cost same base (Ramp.White.law ν Z) (D.image (name X Z)) = cost same base (Ramp.White.law ν X) D := by
  refine le_antisymm ?_ (cost_le_name hν hx hz D)
  refine (cost_le_name hν hz hx _).trans_eq ?_
  rw [image_image,show name Z X ∘ name X Z = id from funext (name_name hx hz),image_id]

theorem charge_name (ν : Ramp.Channel.State) (hx : X ≠ 0) (hz : Z ≠ 0) (i : Label) :
    charge ν Z (name X Z i) = charge ν X i := by
  rcases i with i|j
  · rfl
  have hl := law_pull ν hx hz
  change (∫ p, entry Z (convert X Z j) p ∂Ramp.White.law ν Z) = ∫ p, entry X j p ∂Ramp.White.law ν X
  rw [← hl.map_eq,integral_map hl.measurable.aemeasurable
    (measurable_entry X j).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change score (signal Z (convert X Z j) p.1) _ = score (signal X j p.1) _
  rw [signal_convert hz]
  rfl

theorem entropy_name (hν : IsFreeBoundaryState betaChi ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (D : Finset Label) : H ν Z (D.image (name X Z)) = H ν X D := by
  unfold H
  rw [cost_name hν hx hz,sum_image (name_injective hx hz).injOn]
  simp only [charge_name ν hx hz]

theorem name_truth (A : Finset Site) : (truth A).image (name X Z) = truth A := by
  rw [truth,image_image]
  rfl

theorem name_read (Y : Panel) : Y.read.image (name X Z) = (panelUnit Y X Z).read := by
  rw [Panel.read,image_image]
  rfl

theorem cmi_name (hν : IsFreeBoundaryState betaChi ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (A B C : Finset Label) :
    cmi (H ν Z) (A.image (name X Z)) (B.image (name X Z)) (C.image (name X Z)) =
      cmi (H ν X) A B C := by
  unfold cmi
  simp only [← image_union,entropy_name hν hx hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner
end
