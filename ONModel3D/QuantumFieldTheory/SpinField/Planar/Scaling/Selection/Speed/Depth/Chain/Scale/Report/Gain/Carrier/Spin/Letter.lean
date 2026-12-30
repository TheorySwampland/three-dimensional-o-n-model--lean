module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Private
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Letter layers of a vector with small hidden and private inputs. The
moments of the inputs are taken in the law of the spins, and all
constants depend on the lower bound of the letters only. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed
open NonGaussian (betaChi)
open Meet.Reading (Hilbert event measurable_event)
open Real (exp)
open scoped Classical ENNReal RealInnerProductSpace ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Words containing the origin are enough. -/
theorem root_ext {q : Letters A} (hq : ∀ S x, 0 < entries q S x) {F G : Hilbert q}
    (h : ∀ (S : Finset Site) (x : ↥S → A), 0 ∈ S →
      ⟪(Hilbert.tests q).word S x,F⟫ = ⟪(Hilbert.tests q).word S x,G⟫) : F = G := by
  refine word_ext hq fun S x => ?_
  rw [(Hilbert.tests q).split S (insert 0 S) (subset_insert _ _) x,sum_inner,sum_inner]
  exact sum_congr rfl fun y _ => h _ y (mem_insert_self _ _)

variable [Nonempty A] {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A}
    {P : Recovery.Letter.Sensor A 0 L} {κ δ : ℝ} {X : Ω → ℝ} {V : Ω → A → ℝ}

/-- The function of the spins and of the letter at the origin. -/
@[expose] noncomputable def source (P : Recovery.Letter.Sensor A 0 L) (X : Ω → ℝ) (V : Ω → A → ℝ) (w : Site → A) (σ : Ω) : ℝ :=
  X σ+V σ (w 0)/(P.read σ 0).mass (w 0)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem source_bound (hκ : 0 < κ) (hP : Floor P κ) (w : Site → A) (σ : Ω) :
    |source P X V w σ| ≤ |X σ|+κ⁻¹*total V σ := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_of_pos ((P.read σ 0).positive _),div_eq_inv_mul]
  refine mul_le_mul (inv_anti₀ hκ (hP _ _ _)) ?_ (abs_nonneg _) (inv_nonneg.mpr hκ.le)
  exact single_le_sum (f := fun a => |V σ a|) (fun _ _ => abs_nonneg _) (mem_univ (w 0))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem source_centered (hκ : 0 < κ) (hP : Floor P κ) (hb : Bounded X V)
    (hX : DependsOn X (box (3*L+1) : Set Site)) (hV : ∀ a, DependsOn (fun σ => V σ a) (box L : Set Site)) :
    Centered L 1 (source P X V) := by
  have hR : IsBoundedObservable fun σ => |X σ|+κ⁻¹*total V σ :=
    (abs_bounded hb.1).add ((total_bounded hb.2).smul _)
  obtain ⟨B,hB⟩ := hR.2
  have hbox : (box (3*L+1) : Set Site) ⊆
      (Stress.Fixed.Construction.Mesh.Root.Block.region 0 L (box 1) : Set Site) := by
    refine Finset.coe_subset.mpr ?_
    rw [Stress.Fixed.Construction.Mesh.Root.Block.region_box]
    intro x hx
    have he : 1*Stress.Fixed.Construction.Mesh.Root.Block.width L+L = 3*L+1 := by
      unfold Stress.Fixed.Construction.Mesh.Root.Block.width
      ring
    rw [he,Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,sub_zero]
    exact mem_box_norm.mp hx
  have hbox' : (box L : Set Site) ⊆ (box (3*L+1) : Set Site) :=
    Finset.coe_subset.mpr (Cut.box_subset (by omega))
  refine ⟨⟨fun {w w'} h => ?_,fun w => ?_,B,fun w σ => ?_⟩,fun w σ τ h => ?_⟩
  · have h₀ : w 0 = w' 0 := h 0 (Construction.WallGate.origin_mem 1)
    funext σ
    rw [source,source,h₀]
  · exact hb.1.1.add ((hb.2 _).1.div (P.measurable 0 _))
  · exact (source_bound hκ hP w σ).trans ((le_abs_self _).trans (hB σ))
  · have h₂ : ∀ x ∈ (box (3*L+1) : Set Site), σ x = τ x := fun x hx => h x (hbox hx)
    have h' : ∀ x ∈ (box L : Set Site), σ x = τ x := fun x hx => h₂ x (hbox' hx)
    have h₁ : (P.read σ 0).mass (w 0) = (P.read τ 0).mass (w 0) := by
      refine P.support 0 (w 0) fun x hx => h' x ?_
      simpa [Stress.Fixed.Construction.Mesh.Root.Block.tile,
        Stress.Fixed.Construction.Mesh.Root.Block.center,
        Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,mem_box_norm] using hx
    change X σ+V σ (w 0)/(P.read σ 0).mass (w 0) = X τ+V τ (w 0)/(P.read τ 0).mass (w 0)
    rw [hX h₂,show V σ (w 0) = V τ (w 0) from hV (w 0) h',h₁]

/-- The letter vector is the conditional expectation of its source. -/
theorem reads_vector (h : Reported ν p P κ δ) (hb : Bounded X V)
    (hX : DependsOn X (box (3*L+1) : Set Site)) (hV : ∀ a, DependsOn (fun σ => V σ a) (box L : Set Site))
    {F : Hilbert p} (hF : Reads (reader P) ν F X V) : h.vector (source P X V) = F := by
  have hC := source_centered h.positive h.floor hb hX hV
  refine root_ext h.entries_pos fun S x hs => ?_
  rw [h.word_vector hC.toLocal,hF S x]
  let g (σ : Ω) := X σ+mark (reader P) V S x 0 σ
  have hg : IsBoundedObservable g := by
    have : IsBoundedObservable fun σ => V σ (x ⟨0,hs⟩)/((reader P).read σ 0).mass (x ⟨0,hs⟩) := by
      obtain ⟨B,hB⟩ := (hb.2 (x ⟨0,hs⟩)).2
      refine ⟨(hb.2 _).1.div (P.measurable 0 _),κ⁻¹*B,fun σ => ?_⟩
      rw [abs_div,abs_of_pos (((reader P).read σ 0).positive _),div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ h.positive (h.floor _ _ _)) (hB σ) (abs_nonneg _)
        (inv_nonneg.mpr h.positive.le)
    have he : g = fun σ => X σ+V σ (x ⟨0,hs⟩)/((reader P).read σ 0).mass (x ⟨0,hs⟩) :=
      funext fun σ => congrArg (X σ+·) (dite_eq_left hs)
    rw [he]
    exact hb.1.add this
  have hS : MeasurableSet (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))) :=
    measurable_snd (measurable_event S x)
  have h₁ : ∫ q in Prod.snd ⁻¹' event S x, lift (source P X V) q ∂joint (reader P) ν =
      ∫ q in Prod.snd ⁻¹' event S x, g q.1 ∂joint (reader P) ν := by
    refine setIntegral_congr_fun hS fun q hq => ?_
    have hq' : S.restrict (π := fun _ => A) q.2 = x := hq
    have h₀ : q.2 0 = x ⟨0,hs⟩ := congrFun hq' ⟨0,hs⟩
    change X q.1+V q.1 (q.2 0)/(P.read q.1 0).mass (q.2 0) = X q.1+mark (reader P) V S x 0 q.1
    rw [h₀,mark,dite_eq_left hs]
    rfl
  rw [h₁,← integral_indicator hS]
  have hi : Integrable ((Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))).indicator fun q => g q.1)
      (joint (reader P) ν) := by
    obtain ⟨B,hB⟩ := hg.2
    refine Integrable.indicator ?_ hS
    exact (integrable_const B).mono' (hg.1.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun q => hB q.1)
  rw [joint,Measure.integral_compProd hi]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h₂ : (fun w => (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))).indicator
      (fun q => g q.1) (σ,w)) = (event S x).indicator fun _ => g σ := rfl
  change ∫ w, (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))).indicator (fun q => g q.1) (σ,w)
    ∂(reader P).given σ = g σ*prob (reader P) S x σ
  rw [h₂,integral_indicator (measurable_event S x),integral_const,smul_eq_mul,mul_comm,
    measureReal_restrict_apply_univ,measureReal_def]
  refine congrArg (g σ*·) ?_
  have h₃ := (reader P).given_cylinder σ S x
  refine (congrArg ENNReal.toReal h₃).trans (ENNReal.toReal_ofReal ?_)
  exact prob_nonneg (reader P) S x σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
