module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Start.Kernel

/-! The error caused by the kept density has a square norm bound
on either of the marked free slots needed in the moving terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ}

variable {P : Protocol ↥(slab s w R) K} {q : ↥(slab s w R) → SpinConfiguration N → ℝ}
  {ι : Type} {pass : ι → Record K → SpinConfiguration N → ℝ}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}

theorem Initial.matrix (hi : Initial i j ν R w cost c σ) (hR : 0 < R)
    (hs : s ≤ 1) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : δ ≤ c)
    (h : Keeping P q pass g) (hq : Signal q) (hreg : Regular q ν.toMeasure)
    (hcost : P.total q ν.toMeasure (fun ξ ω => 1 - g K ξ ω) ≤ cost)
    (ξ : Record K) (I : Mark R) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₃ : r ≤ 3) (b : Fin r)
    (M : Matrix X Y ℝ) (e : X × Y → Fin r → ↥(slab s w R)) (he : Function.Injective e)
    (hM : ∀ x y, M x y = Low.cumulantAt (h.walk hreg) (scaled i j ν R _) 0 ξ (e (x,y)) -
      zero i j ν R _ (e (x,y))) :
    norm 2 (Low.keep (fun x y => Lift.test (I.label s w) (e (x,y) b)) M) ≤
      4 * σ * I.size^δ := by
  obtain ⟨t,u,hu,hu',h₁,hI⟩ := I.within hR s w
  have h₂ := hi _ (density_measurable h hreg hq ξ) (fun ω =>
    ⟨(density_range h hreg ξ ω).1,(density_range h hreg ξ ω).2.1.trans
      (density_range h hreg ξ ω).2.2⟩) ((loss_eq h hreg ξ).trans_le hcost) t u hu hu' r hr₁ hr₃ b
  let f : X × Y → Fin r → ↥(slab 1 w R) := fun p a =>
    ⟨(e p a).val,slab_mono hs le_rfl (e p a).property⟩
  have hf : Function.Injective f := fun p p' hpp => he (funext fun a =>
    Subtype.ext (congrArg (fun z : ↥(slab 1 w R) => z.val) (congrFun hpp a)))
  refine le_trans ?_ (h₂.trans (initial_size hσ hδ hδ' hc ((by positivity : (0:ℝ) ≤ 1/R).trans hu)
    hu' h₁))
  refine matrix_square b M _ _ _ f hf (fun x y => ?_) (fun _ _ ht => mem_band hs hI ht)
  rw [hM,joint_eq]
  rfl

/-- Marked errors in the values before any reports are made. -/
structure Errors (F : Low.Flow ↥(slab s w R) K) (i j : Fin N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (δ σ : ℝ) : Prop where
  two : ∀ I : Mark R, norm 2 (Low.keep (fun _ x => Lift.test (I.label s w) x)
    (Matrix.of (F.two 0) - Zero.two i j ν R s w)) ≤ 4 * σ * I.size^δ
  three : ∀ I : Mark R, norm 2 (Low.keep (fun _ x => Lift.test (I.label s w) x.1)
    (Low.initThree F - Zero.three i j ν R s w)) ≤ 4 * σ * I.size^δ

theorem Initial.errors (hi : Initial i j ν R w cost c σ) (hR : 0 < R)
    (hs : s ≤ 1) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : δ ≤ c)
    (h : Keeping P q pass g) (hq : Signal q) (hreg : Regular q ν.toMeasure)
    (hcost : P.total q ν.toMeasure (fun ξ ω => 1 - g K ξ ω) ≤ cost)
    (S : Low.Stop (h.walk hreg))
    (hQ : ∀ x, Walk.Tame ν.toMeasure (scaled i j ν R (slab s w R) x))
    (ξ : Record K) : Errors (S.path hQ ξ) i j ν δ σ := by
  let V := ↥(slab s w R)
  constructor
  · intro I
    exact hi.matrix hR hs hσ hδ hδ' hc h hq hreg hcost ξ I (r := 2) (by decide) (by decide) 1
      (Matrix.of ((S.path hQ ξ).two 0) - Zero.two i j ν R s w)
      (fun p : V × V => ![p.1,p.2]) (fun _ _ e =>
        Prod.ext (congrFun e 0) (congrFun e 1)) (fun _ _ => rfl)
  · intro I
    exact hi.matrix hR hs hσ hδ hδ' hc h hq hreg hcost ξ I (r := 3) (by decide) (by decide) 1
      (Low.initThree (S.path hQ ξ) - Zero.three i j ν R s w)
      (fun p : V × V × V => ![p.1,p.2.1,p.2.2]) (fun _ _ e =>
        Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2)))
      (fun _ _ => by
        simp only [Matrix.sub_apply,Low.initThree,Matrix.of_apply,Low.Stop.path,Low.flow_three,
          Low.thirdAt,Zero.three])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
