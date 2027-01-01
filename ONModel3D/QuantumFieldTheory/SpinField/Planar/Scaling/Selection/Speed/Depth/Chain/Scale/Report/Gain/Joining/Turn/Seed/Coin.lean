module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Token

/-! Read a deposited set of labels or the final trace with normal
tests, preserving the true price at each endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

theorem paired_iff {x : Support.Space F u r X} {y : Support.Space F u r Y} :
    Paired a g x y ↔
      ∀ (f : Table.Map (Fiber F u r X)) (h : Table.Map (Fiber F u r Y)),
        (∀ p q, (nodes p.val).image (item g) = nodes q.val →
          Slot.price F a.val p.val * f p = polarity g.2 p.val * (Slot.price F a.val q.val * h q)) →
        N.eval _ x f = N.eval _ y h := by
  constructor
  · intro hp f h he
    refine hp ((N.eval _).flip f) ((N.eval _).flip h) ⟨f,fun _ => rfl⟩ ⟨h,fun _ => rfl⟩ ?_
    intro p q hi
    change N.eval _ (Support.point a p) f = _ * N.eval _ (Support.point a q) h
    simp only [Support.point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact he p q hi
  intro he L R hL hR hi
  obtain ⟨f,hf⟩ := hL
  obtain ⟨h,hh⟩ := hR
  rw [hf,hh]
  refine he f h fun p q hp => ?_
  have ht := hi p q hp
  rw [hf,hh] at ht
  simpa only [Support.point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] using ht

theorem deposit_related {P Q : Finset Site} {x : Support.Space F u r P}
    {y : Support.Space F u r Q} (hx : P ⊆ X) (hy : Q ⊆ Y)
    (e : P.image (site g.1) = Q) (hp : Paired a g x y) :
    Related a g (deposit F u r hx x) (deposit F u r hy y) := by
  intro f h hi
  rw [deposit,deposit,N.eval_reindex,N.eval_reindex]
  refine paired_iff.mp hp _ _ fun p q he => ?_
  rw [N.pre_apply,N.pre_apply]
  exact hi (entry hx p) (entry hy q) ⟨e,he⟩

theorem Match.full_eq {x : Token F u r X} {y : Token F u r Y} (h : Match g x y)
    (e : X.image (site g.1) = Y) : full x = full y := by
  have hh : tag x = X ↔ tag y = Y := by
    have hs := image_injective (site g.1).injective
    exact ⟨fun he => h.1.symm.trans ((congrArg _ he).trans e),
      fun he => hs (h.1.trans (he.trans e.symm))⟩
  simp only [Start.full,hh]

theorem related_select (e : X.image (site g.1) = Y) {μ : N (Token F u r X)}
    {ν : N (Token F u r Y)} (h : Related a g μ ν) :
    Paired a g (select F u r X μ) (select F u r Y ν) := by
  apply paired_iff.mpr
  intro f v hv
  rw [select,select,N.eval_push,N.eval_push]
  refine h _ _ fun p q hp => ?_
  rw [N.pull_apply,N.pull_apply,hp.full_eq e,mul_left_comm,hv _ _ hp.2,
    mul_left_comm (full q),mul_left_comm (full q)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
