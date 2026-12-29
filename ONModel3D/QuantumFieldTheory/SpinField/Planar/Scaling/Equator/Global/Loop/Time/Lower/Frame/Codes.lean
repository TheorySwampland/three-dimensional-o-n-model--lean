module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Separable

/-! Codes of the exterior records of a family of holes, and their expression
through the codes of another family. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Footprint (J J_le J_mono)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records)
open Planar.Recovery.Plane.Arm.Record (Generates exists_generator)

section Reading

variable {Φ Z : Type*} [MeasurableSpace Φ] [MeasurableSpace Z]

/-- The events that a reading determines up to a null set. -/
@[expose, instance_reducible] def pulled (μ : Measure Φ) (w : Φ → Z) : MeasurableSpace Φ where
  MeasurableSet' S := ∃ T : Set Z, MeasurableSet T ∧ S =ᵐ[μ] w ⁻¹' T
  measurableSet_empty := ⟨∅,MeasurableSet.empty,by simp⟩
  measurableSet_compl := by
    rintro S ⟨T,hT,he⟩
    exact ⟨Tᶜ,hT.compl,he.compl⟩
  measurableSet_iUnion := by
    intro S hS
    choose T hT he using hS
    exact ⟨⋃ i,T i,MeasurableSet.iUnion hT,by
      rw [preimage_iUnion]
      exact EventuallyEqSet.countable_iUnion he⟩

theorem pulled_comp {Y : Type*} [MeasurableSpace Y] {μ : Measure Φ} {w : Φ → Z} {G : Z → Y}
    (hG : Measurable G) : pulled μ (G ∘ w) ≤ pulled μ w := by
  rintro S ⟨T,hT,he⟩
  exact ⟨G ⁻¹' T,hG hT,he⟩

/-- A code whose events are determined by a reading is a function of that reading. -/
theorem read_code {Φ Z : Type*} {m : MeasurableSpace Φ} [MeasurableSpace Φ] [MeasurableSpace Z]
    {μ : Measure Φ} {w : Φ → Z} (hm : m ≤ pulled μ w)
    {y : Φ → Code} (hy : Measurable[m] y) : ∃ F : Z → Code, Measurable F ∧ y =ᵐ[μ] F ∘ w := by
  classical
  have hn (n : ℕ) : MeasurableSet[m] {φ | y φ n = true} :=
    ((measurable_pi_apply n).comp hy) (measurableSet_singleton true)
  choose T hT he using fun n => hm _ (hn n)
  let F (z : Z) (n : ℕ) : Bool := decide (z ∈ T n)
  refine ⟨F,measurable_pi_iff.mpr fun n => ?_,?_⟩
  · exact measurable_of_countable (α := Bool) id |>.comp
      ((measurable_to_bool (by
        have : (fun z => decide (z ∈ T n)) ⁻¹' {true} = T n := by ext z; simp
        rw [this]
        exact hT n)))
  · filter_upwards [ae_all_iff.mpr fun n => (he n).mem_iff] with φ hφ
    funext n
    have h := hφ n
    change y φ n = true ↔ w φ ∈ T n at h
    change y φ n = decide (w φ ∈ T n)
    by_cases hw : w φ ∈ T n
    · simp [hw,h.mpr hw]
    · simpa [hw] using mt h.mp hw

end Reading

variable {ι ι' : Type} {μ : FieldLaw 2} {h : ι → Set ℂ} {h' : ι' → Set ℂ}

/-- Codes generating the record outside all holes and outside all holes but one. -/
structure Codes (μ : FieldLaw 2) (h : ι → Set ℂ) where
  c : Field 2 → Code
  x : ι → Field 2 → Code
  measurable_c : Measurable[outside μ (⋃ k, h k)] c
  measurable_x : ∀ i, Measurable[outside μ (others h i)] (x i)
  generates_c : outside μ (⋃ k, h k) ≤ pulled μ.toMeasure c
  generates_x : ∀ i, outside μ (others h i) ≤ pulled μ.toMeasure (x i)

/-- A generating code of an exterior record determines all its events. -/
theorem generated {Y : Set ℂ} {c : Field 2 → Code} (hc : Generates μ.toMeasure (outside μ Y) c) :
    outside μ Y ≤ pulled μ.toMeasure c := fun _ hS =>
  Planar.Recovery.Plane.Arm.Record.Generates.event
    (mΩ := Planar.Recovery.Plane.Footprint.ambient) hc (J_le μ _) hS

theorem exists_codes (μ : FieldLaw 2) (h : ι → Set ℂ) : Nonempty (Codes μ h) := by
  have := Stress.Shear.Net.Law.countablyGenerated 2
  obtain ⟨c,hc,hg⟩ := exists_generator (mΩ := Planar.Recovery.Plane.Footprint.ambient)
    μ.toMeasure (J_le μ (closure (⋃ k, h k))ᶜ)
  choose x hx hy using fun i => exists_generator (mΩ := Planar.Recovery.Plane.Footprint.ambient)
    μ.toMeasure (J_le μ (closure (others h i))ᶜ)
  exact ⟨⟨c,x,hc,hx,generated hg,fun i => generated (hy i)⟩⟩

/-- The common code and all slot codes together. -/
@[expose] def Codes.read (K : Codes μ h) (φ : Field 2) : Code × (ι → Code) := (K.c φ,fun i => K.x i φ)

theorem Codes.measurable_common (K : Codes μ h) : Measurable K.c :=
  K.measurable_c.mono (J_le μ _) le_rfl

theorem Codes.measurable_slot (K : Codes μ h) (i : ι) : Measurable (K.x i) :=
  (K.measurable_x i).mono (J_le μ _) le_rfl

theorem Codes.measurable_read (K : Codes μ h) : Measurable K.read :=
  K.measurable_common.prodMk (measurable_pi_iff.mpr K.measurable_slot)

/-- The codes carried by a chart presented through field records. -/
@[expose] def Record.codes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] {Ω : H} {j : space μ →ₗᵢ[ℂ] H} {q : Chart ι Code Code}
    {e : Planar.Recovery.Plane.Arm.Product.Coordinates q Ω j} (R : Record h e) : Codes μ h where
  c := R.c
  x := R.x
  measurable_c := R.measurable_c
  measurable_x := R.measurable_x
  generates_c := generated R.generates_c
  generates_x i := generated (R.generates_x i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}

/-- If the exteriors of a family are covered by exteriors of another family,
its codes are functions of the codes of that family. -/
theorem exists_records [Finite ι] (s : Sector Ω M D j) (K : Codes μ h) (K' : Codes μ h')
    (q : Chart ι Code Code) (q' : Chart ι' Code Code) (I : ι → Set ι')
    (hc : closure (⋃ k, h' k) ⊆ closure (⋃ k, h k))
    (hx : ∀ i, ∃ t : Finset ι', t.Nonempty ∧ ↑t ⊆ I i ∧
      (closure (others h i))ᶜ ⊆ ⋃ k ∈ t, (closure (others h' k))ᶜ) :
    ∃ r : Records q q' I, K.c =ᵐ[μ.toMeasure] r.base ∘ K'.c ∧
      K.read =ᵐ[μ.toMeasure] r.map ∘ K'.read := by
  have hbase : outside μ (⋃ k, h k) ≤ pulled μ.toMeasure K'.c :=
    (J_mono (compl_subset_compl.mpr hc)).trans K'.generates_c
  obtain ⟨f,hf,ef⟩ := read_code hbase K.measurable_c
  have hslot (i : ι) : ∃ F : Code × (I i → Code) → Code, Measurable F ∧
      K.x i =ᵐ[μ.toMeasure] fun φ => F (K'.c φ,fun k => K'.x k.val φ) := by
    obtain ⟨t,ht,hti,hcov⟩ := hx i
    have hle : outside μ (others h i) ≤
        pulled μ.toMeasure (fun φ => (K'.c φ,fun k : I i => K'.x k.val φ)) := by
      refine (s.cover t _ _ ht (fun _ _ => isClosed_closure.isOpen_compl) hcov).trans
        (iSup₂_le fun k hk => (K'.generates_x k).trans ?_)
      have hm : Measurable (fun z : Code × (I i → Code) => z.2 ⟨k,hti hk⟩) :=
        (measurable_pi_apply _).comp measurable_snd
      exact pulled_comp (μ := μ.toMeasure) (w := fun φ => (K'.c φ,fun k : I i => K'.x k.val φ)) hm
    exact read_code hle (K.measurable_x i)
  choose F hF eF using hslot
  refine ⟨⟨f,fun i c x => F i (c,x),hf,fun i => hF i⟩,ef,?_⟩
  filter_upwards [ef,eventually_countable_forall.mpr eF] with φ h₁ h₂
  exact Prod.ext h₁ (funext h₂)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
