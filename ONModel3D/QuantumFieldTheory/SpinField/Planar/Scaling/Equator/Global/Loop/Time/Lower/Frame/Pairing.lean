module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Codes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Proper.Extension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Generate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! Two-hole charts for each hole of a family against the union of the others.
The operators of the one-hole events do not depend on the chart used to realize them. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records cut Omit redraw measurable_redraw)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : FieldLaw 2}

/-- A two-hole chart presented by field records, with each one-sided record
commuting with the algebra of the opposite hole. -/
structure Pairing (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (j : space μ →ₗᵢ[ℂ] H) (X Y : Set ℂ) where
  q : Chart (Fin 2) Code Code
  e : Planar.Recovery.Plane.Arm.Product.Coordinates q Ω j
  multipliers : e.In D
  record : Record ![X,Y] e
  first : ∀ s hs, e.U.conjStarAlgEquiv (q.side 0 s hs) ∈ (M Y).commutant
  second : ∀ s hs, e.U.conjStarAlgEquiv (q.side 1 s hs) ∈ (M X).commutant

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H}

/-- The physical restriction to a joint event of the chart. -/
@[expose] def Pairing.op {X Y : Set ℂ} (P : Pairing Ω M D j X Y) (T : Set (Code × (Fin 2 → Code)))
    (hT : MeasurableSet T) : H →L[ℂ] H := P.e.U.conjStarAlgEquiv (cut P.q.law T hT)

theorem Pairing.restricts {X Y : Set ℂ} (P : Pairing Ω M D j X Y) (s : Sector Ω M D j)
    (T : Set (Code × (Fin 2 → Code))) (hT : MeasurableSet T) :
    Restricts j (P.record.read ⁻¹' T) (P.op T hT) := P.record.restricts s P.multipliers T hT

theorem Pairing.op_congr {X Y : Set ℂ} (P : Pairing Ω M D j X Y) {T T' : Set (Code × (Fin 2 → Code))}
    {hT : MeasurableSet T} {hT' : MeasurableSet T'} (h : T = T') : P.op T hT = P.op T' hT' := by
  subst h
  rfl

@[simp] theorem others_zero (X Y : Set ℂ) : others ![X,Y] 0 = Y := by
  ext w
  simp [others]

@[simp] theorem others_one (X Y : Set ℂ) : others ![X,Y] 1 = X := by
  ext w
  simp [others]

theorem union_pair (X Y : Set ℂ) : (⋃ k, ![X,Y] k) = X ∪ Y := by
  ext w
  simp

variable {ι : Type} {h : ι → Set ℂ}

theorem others_subset {i k : ι} (hne : i ≠ k) : h i ⊆ others h k :=
  subset_iUnion₂ (s := fun l (_ : l ≠ k) => h l) i hne

theorem union_others (h : ι → Set ℂ) (i : ι) : h i ∪ others h i = ⋃ k, h k := by
  ext w
  constructor
  · rintro (hw | hw)
    · exact mem_iUnion.mpr ⟨i,hw⟩
    · obtain ⟨k,_,hw⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion.mpr ⟨k,hw⟩
  · intro hw
    obtain ⟨k,hw⟩ := mem_iUnion.mp hw
    by_cases hk : k = i
    · exact Or.inl (hk ▸ hw)
    · exact Or.inr (others_subset hk hw)

variable [DecidableEq ι]

/-- The chosen hole is read from the first side and every other hole from the second. -/
@[expose] def sides (i k : ι) : Set (Fin 2) := {if k = i then 0 else 1}

variable [Fintype ι]

/-- Read the codes of a family through one of its two-hole charts. -/
theorem Pairing.exists_records (s : Sector Ω M D j) {i : ι} (P : Pairing Ω M D j (h i) (others h i))
    (K : Codes μ h) (q : Chart ι Code Code) :
    ∃ r : Records q P.q (sides i), K.c =ᵐ[μ.toMeasure] r.base ∘ P.record.c ∧
      K.read =ᵐ[μ.toMeasure] r.map ∘ P.record.read := by
  refine Frame.exists_records s K P.record.codes q P.q (sides i) ?_ fun k => ?_
  · rw [union_pair,union_others]
  · refine ⟨{if k = i then 0 else 1},Finset.singleton_nonempty _,by simp [sides],?_⟩
    simp only [Finset.mem_singleton,iUnion_iUnion_eq_left]
    by_cases hk : k = i
    · subst k
      simp
    · simp only [hk,ite_false,others_one]
      exact compl_subset_compl.mpr (closure_mono (others_subset (Ne.symm hk)))

/-- The event that one slot, read with the common record, lies in a given set. -/
@[expose] def slotEvent (k : ι) (s : Set (Code × Code)) : Set (Code × (ι → Code)) :=
  (fun z => (z.1,z.2 k)) ⁻¹' s

omit [DecidableEq ι] [Fintype ι] in
theorem measurable_slotEvent (k : ι) {s : Set (Code × Code)} (hs : MeasurableSet s) :
    MeasurableSet (slotEvent k s) :=
  (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) hs

section Family

variable (hopen : ∀ i, IsOpen (h i)) (hne : ∀ i, (h i).Nonempty) (s : Sector Ω M D j)
    (P : ∀ i, Pairing Ω M D j (h i) (others h i)) (K : Codes μ h) {q : Chart ι Code Code}
    (r : ∀ i, Records q (P i).q (sides i))
    (hr : ∀ i, K.read =ᵐ[μ.toMeasure] (r i).map ∘ (P i).record.read)

omit [Fintype ι] in
private theorem slot_preimage (i k : ι) (t : Set (Code × Code)) :
    (r i).map ⁻¹' slotEvent k t =
      (fun z : Code × (Fin 2 → Code) => (z.1,z.2 (if k = i then 0 else 1))) ⁻¹'
        ((fun p : Code × Code => ((r i).base p.1,(r i).slot k p.1 (fun _ => p.2))) ⁻¹' t) := by
  ext z
  have he : (fun m : sides i k => z.2 m.val) = fun _ => z.2 (if k = i then 0 else 1) := by
    funext m
    exact congrArg z.2 m.property
  change ((r i).base z.1,(r i).slot k z.1 (fun m => z.2 m.val)) ∈ t ↔ _
  rw [he]
  rfl

omit [Fintype ι] in
private theorem measurable_slice (i k : ι) {t : Set (Code × Code)} (ht : MeasurableSet t) :
    MeasurableSet ((fun p : Code × Code =>
      ((r i).base p.1,(r i).slot k p.1 (fun _ => p.2))) ⁻¹' t) :=
  (((r i).measurable_base.comp measurable_fst).prodMk ((r i).measurable_slot k |>.comp
    (measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => measurable_snd)))) ht

include s hr in
omit [Fintype ι] in
private theorem marked (i : ι) (S : Set (Code × (ι → Code))) (hS : MeasurableSet S) :
    Marks j (K.read ⁻¹' S) ((P i).op ((r i).map ⁻¹' S) ((r i).measurable_map hS) Ω) := by
  refine (((P i).restricts s _ _).marks s.vacuum).congr ?_
  filter_upwards [hr i] with φ hφ
  change (r i).map ((P i).record.read φ) ∈ S ↔ K.read φ ∈ S
  rw [hφ]
  rfl

include hopen hne s hr in
omit [Fintype ι] in
/-- Every two-hole chart gives the same operator to a one-hole event. -/
theorem op_agree (i k : ι) (t : Set (Code × Code)) (ht : MeasurableSet t) :
    (P i).op ((r i).map ⁻¹' slotEvent k t) ((r i).measurable_map (measurable_slotEvent k ht)) =
      (P k).op ((r k).map ⁻¹' slotEvent k t) ((r k).measurable_map (measurable_slotEvent k ht)) := by
  by_cases hk : k = i
  · subst k
    rfl
  refine s.unique (hopen i) (hne i) ?_ ?_ (.of_forall fun _ => Iff.rfl)
    (marked s P K r hr i _ (measurable_slotEvent k ht))
    (marked s P K r hr k _ (measurable_slotEvent k ht))
  · have he := slot_preimage P r i k t
    rw [ite_eq_right hk] at he
    rw [(P i).op_congr (hT' := (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd))
      (measurable_slice P r i k ht)) he]
    exact (P i).second _ (measurable_slice P r i k ht)
  · have he := slot_preimage P r k k t
    rw [ite_eq_left rfl] at he
    rw [(P k).op_congr (hT' := (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
      (measurable_slice P r k k ht)) he]
    exact anti (s.ambient.generated.mono (others_subset (Ne.symm hk)))
      ((P k).first _ (measurable_slice P r k k ht))

include hopen hne s hr in
omit [Fintype ι] in
/-- The operator of a one-hole event commutes with every other hole, in every chart. -/
theorem op_remote (i : ι) {k l : ι} (hkl : k ≠ l) (t : Set (Code × Code)) (ht : MeasurableSet t) :
    (P i).op ((r i).map ⁻¹' slotEvent k t) ((r i).measurable_map (measurable_slotEvent k ht)) ∈
      (M (h l)).commutant := by
  rw [op_agree hopen hne s P K r hr i k t ht]
  have he := slot_preimage P r k k t
  rw [ite_eq_left rfl] at he
  rw [(P k).op_congr (hT' := (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    (measurable_slice P r k k ht)) he]
  exact anti (s.ambient.generated.mono (others_subset (Ne.symm hkl)))
    ((P k).first _ (measurable_slice P r k k ht))

include hopen hne s hr in
/-- An event that does not read a hole commutes with the algebra of that hole. -/
theorem op_omit [Nontrivial ι] (i l : ι) (S : Set (Code × (ι → Code))) (hS : MeasurableSet S)
    (ho : Omit l S) :
    (P i).op ((r i).map ⁻¹' S) ((r i).measurable_map hS) ∈ (M (h l)).commutant := by
  let x₀ : Code := fun _ => false
  let φ (z : Code × (Fin 2 → Code)) := redraw l ((r i).map z) x₀
  have hφ : Measurable φ :=
    (measurable_redraw l).comp ((r i).measurable_map.prodMk measurable_const)
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA => ?_
  let T := (P i).e.U.conjStarAlgEquiv.symm A
  have hT : (P i).e.U.conjStarAlgEquiv T = A := StarAlgEquiv.apply_symm_apply _ _
  have hside (k : ι) (hk : k ≠ l) (t : Set (Code × Code)) (ht : MeasurableSet t) :
      Commute T (cut (P i).q.law ((r i).map ⁻¹' slotEvent k t)
        ((r i).measurable_map (measurable_slotEvent k ht))) := by
    have hc : Commute A ((P i).op ((r i).map ⁻¹' slotEvent k t)
        ((r i).measurable_map (measurable_slotEvent k ht))) :=
      VonNeumannAlgebra.mem_commutant_iff.mp (op_remote hopen hne s P K r hr i hk t ht) A hA
    simpa only [Pairing.op,StarAlgEquiv.symm_apply_apply] using
      hc.map (P i).e.U.conjStarAlgEquiv.symm
  obtain ⟨m,hm⟩ := exists_ne l
  have hall := commute_sides (P i).q.law φ hφ T (fun k t ht => by
    by_cases hk : k = l
    · subst k
      let t' : Set (Code × Code) := (fun p => (p.1,x₀)) ⁻¹' t
      have ht' : MeasurableSet t' := (measurable_fst.prodMk measurable_const) ht
      have hc := hside m hm t' ht'
      have he : (fun y => ((φ y).1,(φ y).2 l)) ⁻¹' t = (r i).map ⁻¹' slotEvent m t' := by
        ext y
        simp [φ,redraw,slotEvent,t']
      have hh := (P i).op_congr (hT := ((measurable_fst.prodMk ((measurable_pi_apply l).comp
        measurable_snd)).comp hφ) ht) (hT' := (r i).measurable_map (measurable_slotEvent m ht')) he
      exact ((P i).e.U.conjStarAlgEquiv.injective hh) ▸ hc
    · have he : (fun y => ((φ y).1,(φ y).2 k)) ⁻¹' t = (r i).map ⁻¹' slotEvent k t := by
        ext y
        simp [φ,redraw,slotEvent,Function.update_of_ne hk]
      have hh := (P i).op_congr (hT := ((measurable_fst.prodMk ((measurable_pi_apply k).comp
        measurable_snd)).comp hφ) ht) (hT' := (r i).measurable_map (measurable_slotEvent k ht)) he
      exact ((P i).e.U.conjStarAlgEquiv.injective hh) ▸ hside k hk t ht) S hS
  have he : φ ⁻¹' S = (r i).map ⁻¹' S := by
    ext y
    exact ho ((r i).map y) x₀
  have hc := hall.map (P i).e.U.conjStarAlgEquiv
  rw [hT] at hc
  have hh := (P i).op_congr (hT := hφ hS) (hT' := (r i).measurable_map hS) he
  rw [← hh]
  exact hc.eq

end Family

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
