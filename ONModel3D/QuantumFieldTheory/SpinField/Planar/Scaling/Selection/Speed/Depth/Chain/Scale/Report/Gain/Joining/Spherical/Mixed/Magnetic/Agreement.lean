module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Change

/-! Track the domain of all labels, including finite sums and products
of inserted words. Intermediate kernels only need to agree here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open QFTInfra.Foundation (radius)
open Atlas (change openDomain)
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [CommRing J]
    {F : Frame κ} {v : Family} {z w : Atlas.Space} {x y : Space J}

def Valid (z w : Atlas.Space) (v : Family) := ∀ i, (v.2 i).center ∈ openDomain z w

def allowed (J : Type) [CommRing J] (z w : Atlas.Space) : Submodule J (Space J) :=
  Submodule.span J {x | ∃ v : Family, Valid z w v ∧ word J v = x}

theorem Valid.word (h : Valid z w v) : Mark.word J v ∈ allowed J z w :=
  Submodule.subset_span ⟨_,h,rfl⟩

theorem Valid.join {u : Family} (h : Valid z w v) (h' : Valid z w u) :
    Valid z w (Flow.join v u) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Flow.join,Fin.append_left] using h i
  | right i => simpa only [Flow.join,Fin.append_right] using h' i

theorem allow_mul (h : x ∈ allowed J z w) (h' : y ∈ allowed J z w) :
    x*y ∈ allowed J z w := by
  refine Submodule.span_induction (p := fun x _ => x*y ∈ allowed J z w) ?_
    (by rw [zero_mul]; exact Submodule.zero_mem _) ?_ ?_ h
  · rintro _ ⟨u,hu,rfl⟩
    refine Submodule.span_induction (p := fun y _ => word J u*y ∈ allowed J z w) ?_
      (by rw [mul_zero]; exact Submodule.zero_mem _) ?_ ?_ h'
    · rintro _ ⟨v,hv,rfl⟩
      rw [← word_join]
      exact (hu.join hv).word
    · intro v a _ _ hv ha
      rw [mul_add]
      exact Submodule.add_mem _ hv ha
    intro a v _ hv
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hv
  · intro v a _ _ hv ha
    rw [add_mul]
    exact Submodule.add_mem _ hv ha
  intro a v _ hv
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ hv

theorem allow_prod {ι : Type} {I : Finset ι} {f : ι → Space J}
    (h : ∀ i ∈ I, f i ∈ allowed J z w) : ∏ i ∈ I, f i ∈ allowed J z w := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    have hv : Valid z w (ring Frame.unit 0) := fun i => Fin.elim0 i
    have hu := hv.word (J := J)
    have : IsEmpty (Fin (ring Frame.unit 0).1) := inferInstanceAs (IsEmpty (Fin 0))
    rw [word,prod_of_isEmpty (ι := Fin (ring Frame.unit 0).1)] at hu
    exact hu
  | @insert i I hi ih =>
    rw [prod_insert hi]
    exact allow_mul (h i (mem_insert_self ..)) (ih fun j hj => h _ (mem_insert_of_mem hj))

def Compatible (L M : Space J →ₗ[J] J) (z w : Atlas.Space) :=
  ∀ v, Valid z w v → M (word J v) = L (word J v)

theorem Compatible.apply {L M : Space J →ₗ[J] J} (h : Compatible L M z w)
    (hx : x ∈ allowed J z w) : M x = L x := by
  refine Submodule.span_induction (p := fun x _ => M x = L x) ?_ (by rw [map_zero,map_zero])
    (fun _ _ _ _ ha hb => by rw [map_add,map_add,ha,hb])
    (fun _ _ _ ha => by rw [map_smul,map_smul,ha]) hx
  rintro _ ⟨v,hv,rfl⟩
  exact h v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end

/-! Transport the magnetic word functional. Both the weights and the
collision convention are preserved. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Atlas (chart unit unit_pos change openDomain north north_norm)
open UniqueCFT.Kelvin (inv inv_inv)
variable {K : Kernel 2} {δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}
  {x : Fin n → Point 2} {z w : Atlas.Space}

open Letter.Period.Magnetic.Short (locations units)
variable {v : Family}

theorem location (z w : Atlas.Space) (v : Family) :
    locations (place z w v) = change z w ∘ locations v := by
  funext i
  exact center z w _

theorem tags (z w : Atlas.Space) (v : Family) :
    (fun i => ((place z w v).2 i).pin.2.2) = fun i => (v.2 i).pin.2.2 := by
  funext i
  change (item z w (v.2 i)).pin.2.2 = _
  cases v.2 i <;> rfl

theorem charges (z w : Atlas.Space) (v : Family) (δ : ℝ) :
    units (fun x => x^δ) (place z w v) =
      units (fun x => x^δ) v * ∏ i, (scale z w (locations v i)).val^δ := by
  rw [units,units,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change (item z w (v.2 i)).first^δ = _
  rw [first,Real.mul_rpow (scale z w _).property.le (v.2 i).first_pos.le,mul_comm]
  rfl

theorem agree (h : (magneticExtension K).IsConformal (fun _ => δ))
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Compatible (Grade.law K δ) (induced (Grade.law K δ) z w) z w := by
  intro v hv
  rw [induced,LinearMap.comp_apply,AlgHom.toLinearMap_apply,lift_word]
  change moment (Grade.law K δ) (place z w v) = moment (Grade.law K δ) v
  rw [Grade.law_entry h,Grade.law_entry h,location,tags]
  by_cases he : Function.Injective (locations v)
  · erw [ite_eq_left he,ite_eq_left (injective hz hw he hv),charges,mul_assoc,
      scalar h _ hz hw he hv]
  have hn : ¬Function.Injective (change z w ∘ locations v) :=
    fun hi => he (fun _ _ hj => hi (congrArg (change z w) hj))
  erw [ite_eq_right he,ite_eq_right hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
