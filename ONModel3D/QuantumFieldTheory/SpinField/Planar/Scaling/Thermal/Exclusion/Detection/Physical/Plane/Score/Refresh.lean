module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Angular

/-! Replace the remote angular report by two vacuum predictions.
The second redraw can retain a whole thick wall. It must include
the support of every remote reading from the first experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

variable {O : ι → Set Site}

def fresh (a b : ℝ) (T J : ι → Set Site) {α : Type} [Fintype α]
    (U : ι → α → Reading) (i : ι) : Reading :=
  pair (U i) (applyWeight a b (T i) (J i) (U i))

theorem refresh (hS : IsRawField S) (hg : g.On L)
    [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsFiniteMeasure (η i)]
    (hs : Separated l D η)
    (hm : StepDensity h l j g B D ρ (fun _ => vacuum))
    (hd : Dominates l D ρ η)
    (he : ∀ᶠ i in l, B i ⊆ T i ∧ T i ⊆ H i ∧ L i ∩ H i ⊆ J i ∧ L i ⊆ O i ∧ T i ⊆ O i)
    (hq : Dominates l O (fun i => replaced (H i) (J i)) η)
    (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ (α : Type) (_ : Fintype α) (F : α → Decision I),
      let U := fun i d => g.score (F d) i
      (∀ i, Partition (U i)) ∧
      (∀ᶠ i in l, (∫ σ, fresh a b T J U i σ ∂vacuum) < ε ∧
        (∫ σ, 1 - fresh a b T J U i σ ∂η i) < ε) := by
  let a := ε/2
  have ha : 0 < a := half_pos hε
  obtain ⟨δ,hδ,hr⟩ := hq _ ha
  obtain ⟨Z,hZ,hz⟩ := hs.switched hd hm (lt_min ha (mul_pos ha hδ))
  obtain ⟨α,hα,F,Y,hY,hy,h₁,h₂⟩ := coordinates hZ
  let b := a/(Fintype.card α + 1:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hb' : (Fintype.card α : ℝ)*b < a := by
    have ht : ((Fintype.card α : ℝ)+1)*b = a := mul_div_cancel₀ _ (by positivity)
    linarith
  let U := fun i d => g.score (F d) i
  have hp (i) : Partition (U i) := ⟨fun d => g.valid hS (F d) i,h₁ i⟩
  refine ⟨a,ha,b,hb,α,hα,F,hp,?_⟩
  filter_upwards [hr,he,hz,hy,eventually_all.mpr (fun d => hg.decision (F d))] with i hi hi' hz' hy' hu
  obtain ⟨ht,hh,hl,hL,hT⟩ := hi'
  let V := fun d => Y d i
  let W := applyWeight a b (T i) (J i) (U i)
  have hv (d) : Valid (V d) := hY d i
  have hw (d) : Valid (W d) := weight_valid a b _ _ ((hp i).valid d)
  have hs' (d) : DependsOn (V d) (T i) := (hy' d).mono ht
  have heq : pair (U i) V = Z i := funext (h₂ i)
  constructor
  · exact ((hp i).keep ha hb (T i) (J i)).trans_lt
      ((add_lt_add_right hb' a).trans_eq (add_halves ε))
  have hc : (∫ σ, pair (U i) (missed V W) σ ∂replaced (H i) (J i)) < δ := by
    apply (mul_lt_mul_iff_right₀ ha).mp
    refine ((hp i).drop hv ha hb hl hh hu hs').trans_lt ?_
    rw [heq]
    exact hz'.1.trans_le (min_le_right ..)
  have hw' (d) : DependsOn (W d) (T i) := weight_on ..
  have hm' := hi _ ((hp i).pair_valid (missed_valid hv hw)) (missed_on hL hT hu hs' hw') hc
  refine ((hp i).compare hv hw (η i)).trans_lt ?_
  rw [heq]
  exact (add_lt_add (hz'.2.trans_le (min_le_left ..)) hm').trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
