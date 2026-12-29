module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate.Step

/-! Simultaneous lattice and alphabet symmetries of one actual
stationary reporting law. The action on tests is precomposition with
the transformed letters at the transformed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type}

def relabel (u : Equiv.Perm Site) (v : Equiv.Perm A) (x : Site → A) (i : Site) :=
  v.symm (x (u i))

structure Cubic (Γ : Type) [Group Γ] [Fintype A] [MeasurableSpace A]
    {m : ℕ} (K : Channel (width m) A) (q : Letters A) where
  site : Γ →* Equiv.Perm Site
  letter : Γ →* Equiv.Perm A
  add : ∀ g i j, site g (i+j) = site g i + site g j
  cube : ∀ g n i, i ∈ box n ↔ site g i ∈ box n
  law : ∀ g, q.map (relabel (site g) (letter g)) = q
  rule : ∀ g x i a,
    (K.rule (K.input (relabel (site g) (letter g) x) i)).mass ((letter g).symm a) =
      (K.rule (K.input x (site g i))).mass a

namespace Cubic

variable {Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)

def act (g : Γ) := relabel (U.site g) (U.letter g)

theorem act_one (x : Site → A) : U.act 1 x = x := by
  rw [act,map_one,map_one]
  rfl

theorem act_mul (g h : Γ) (x : Site → A) :
    U.act (g*h) x = U.act h (U.act g x) := by
  simp only [act,map_mul]
  rfl

theorem act_inv (g : Γ) (x : Site → A) : U.act g (U.act g⁻¹ x) = x := by
  rw [← act_mul,inv_mul_cancel,act_one]

theorem act_shift (g : Γ) (u : Site) (x : Site → A) :
    Reference.shift u (U.act g x) = U.act g (Reference.shift (U.site g u) x) := by
  funext i
  simp only [Reference.shift,act,relabel,U.add]

def index (g : Γ) (n : ℕ) : Equiv.Perm ↥(box n) :=
  (U.site g).subtypeEquiv (U.cube g n)

def pattern (g : Γ) (n : ℕ) (v : ↥(box n) → A) (i : ↥(box n)) :=
  (U.letter g).symm (v (U.index g n i))

theorem restrict_act (g : Γ) (n : ℕ) (x : Site → A) :
    (box n).restrict (U.act g x) = U.pattern g n ((box n).restrict x) := rfl

theorem pattern_one (n : ℕ) (v : ↥(box n) → A) : U.pattern 1 n v = v := by
  funext i
  rw [pattern,map_one]
  exact congrArg v (Subtype.ext (show U.site 1 i.val = i.val by rw [map_one]; rfl))

theorem pattern_mul (g h : Γ) (n : ℕ) (v : ↥(box n) → A) :
    U.pattern (g*h) n v = U.pattern h n (U.pattern g n v) := by
  have he (i : ↥(box n)) : U.index (g*h) n i = U.index g n (U.index h n i) :=
    Subtype.ext (show U.site (g*h) i.val = U.site g (U.site h i.val) by rw [map_mul]; rfl)
  funext i
  simp only [pattern,map_mul,he]
  rfl

theorem pattern_inv (g : Γ) (n : ℕ) (v : ↥(box n) → A) :
    U.pattern g n (U.pattern g⁻¹ n v) = v := by
  rw [← pattern_mul,inv_mul_cancel,pattern_one]

theorem event_inv (g : Γ) (n : ℕ) (v : ↥(box n) → A) :
    U.act g⁻¹ ⁻¹' event (box n) v = event (box n) (U.pattern g n v) := by
  ext x
  change (box n).restrict (U.act g⁻¹ x) = v ↔ (box n).restrict x = U.pattern g n v
  rw [restrict_act]
  constructor
  · intro he
    rw [← he,pattern_inv]
  intro he
  rw [he,← pattern_mul,mul_inv_cancel,pattern_one]

theorem columns (g : Γ) (n : ℕ) (v : ↥(box n) → A) (x : Site → A) :
    (K.block (box n) ((K.support (box n)).restrict (U.act g x))).mass (U.pattern g n v) =
      (K.block (box n) ((K.support (box n)).restrict x)).mass v := by
  change (∏ i : ↥(box n), (K.rule (K.input (U.act g x) i.val)).mass (U.pattern g n v i)) =
    ∏ i : ↥(box n), (K.rule (K.input x i.val)).mass (v i)
  exact Fintype.prod_equiv (U.index g n) _ _ fun i => U.rule g x i.val (v (U.index g n i))

variable [MeasurableSingletonClass A]

theorem preserves (g : Γ) : MeasurePreserving (U.act g) q.toMeasure q.toMeasure :=
  ⟨Measurable.of_eval fun i => (measurable_of_finite (U.letter g).symm).comp
    (measurable_pi_apply (U.site g i)),congrArg ProbabilityMeasure.toMeasure (U.law g)⟩

def operator (g : Γ) : Hilbert q →L[ℝ] Hilbert q :=
  (Lp.compMeasurePreservingₗᵢ ℝ (U.act g) (U.preserves g)).toContinuousLinearMap

theorem operator_ae (g : Γ) (f : Hilbert q) :
    ⇑(U.operator g f) =ᵐ[q.toMeasure] ⇑f ∘ U.act g :=
  Lp.coeFn_compMeasurePreserving f (U.preserves g)

theorem operator_one (f : Hilbert q) : U.operator 1 f = f := by
  apply Lp.ext
  exact (U.operator_ae 1 f).trans (.of_forall fun x => congrArg f (U.act_one x))

theorem operator_mul (g h : Γ) (f : Hilbert q) :
    U.operator (g*h) f = U.operator g (U.operator h f) := by
  apply Lp.ext
  have he := (U.operator_ae g (U.operator h f)).trans
    ((U.preserves g).quasiMeasurePreserving.ae_eq_comp (U.operator_ae h f))
  exact (U.operator_ae _ _).trans ((EventuallyEq.of_eq (funext fun x =>
    congrArg f (U.act_mul g h x))).trans he.symm)

theorem operator_shift (hh : Homogeneous q) (g : Γ) (u : Site) (f : Hilbert q) :
    U.operator g (translate hh u f) = translate hh (U.site g u) (U.operator g f) := by
  apply Lp.ext
  have he := (translate_ae hh (U.site g u) (U.operator g f)).trans
    ((shift_preserves hh _).quasiMeasurePreserving.ae_eq_comp (U.operator_ae g f))
  refine ((U.operator_ae g _).trans
    ((U.preserves g).quasiMeasurePreserving.ae_eq_comp (translate_ae hh u f))).trans ?_
  exact (EventuallyEq.of_eq (funext fun x => congrArg f (U.act_shift g u x))).trans he.symm

theorem operator_norm (g : Γ) (f : Hilbert q) : ‖U.operator g f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (U.act g) (U.preserves g)).norm_map f

theorem operator_moment (g : Γ) (f : Hilbert q) (p : ℕ) :
    lpNorm (U.operator g f) p q.toMeasure = lpNorm f p q.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae (U.operator_ae g f)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (Lp.memLp f).aestronglyMeasurable (U.preserves g))

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
