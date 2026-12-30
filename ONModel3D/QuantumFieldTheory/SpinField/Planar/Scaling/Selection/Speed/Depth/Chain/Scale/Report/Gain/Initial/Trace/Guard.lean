module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Cascade

/-! Stationary inputs pay the same transition budget as physical inputs. Only the fine-site count requires separation, and only for the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Reflect.Readout (Separated)

inductive Mode where
  | volume
  | annulus (d c J : ℝ)

def Mode.ok {A : Type} [MeasurableSpace A] (b : Mode) (p : Letters A) : Prop :=
  match b with
  | .volume => True
  | .annulus d c J => Separated p d c J

structure Guard (b : Mode) (ν : ProbabilityMeasure Ω) (w : Price) (F B : Type)
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] : Prop where
  crowd : ∀ {z z' : Letters (F × B)}, b.ok z → Physical ν z' →
    ∀ {M : Pair}, M.moment 2 ≤ w.drift → Near M z z' w.h →
    ∀ {T S}, Buffered T S w.h → (S.card:ℝ) ≤ w.cap →
      SparseAt z z' w.h T S w.level w.k w.exceptional

variable {ν : ProbabilityMeasure Ω} {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B]

def Guarded (b : Mode) (ν : ProbabilityMeasure Ω) (w : Price) :
    ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
      Route B F → Prop
  | _, _, _, _, _, @Route.last _ _ F _ _ _ _ _ => Guard b ν w F B
  | _, _, _, _, _, @Route.next _ _ F C _ _ _ _ _ _ _ _ _ r => Guard b ν w F C ∧ Guarded b ν w r

variable {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {p p' : Letters F} {q q' : Letters B} {b : Mode} {w : Price} {K : F → Law B}
    {z z' : Letters (F × B)} {α D : ℝ}

theorem eventually_guarded {ι : Type} {l : Filter ι} {w : ι → Price} {b : ι → Mode}
    (r : Route B F)
    (h : ∀ (A C : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C],
      ∀ᶠ i in l, Guard (b i) ν (w i) A C) : ∀ᶠ i in l, Guarded (b i) ν (w i) r := by
  induction r with
  | @last A _ _ _ _ _ => exact h A B
  | @next A C _ _ _ _ _ _ _ _ _ _ ih => exact (h A C).and ih

theorem Mode.pack {m : ℕ} {x : Letters (Word F m)} (h : b.ok p) (a : Packed p x) : b.ok x := by
  cases b with
  | volume => trivial
  | annulus _ _ _ => exact a.separated h

theorem Mode.step (h : b.ok p) (a : Link K p z q) : b.ok z ∧ b.ok q := by
  cases b with
  | volume => exact ⟨True.intro,True.intro⟩
  | annulus _ _ _ => exact ⟨a.separated h,a.out_separated h⟩

def Fits (w : Price) (α D : ℝ) : Prop :=
  16 ≤ w.h ∧ D * Real.exp (-(α*w.h)) ≤ w.tolerance

theorem Guard.pass {T S : Finset Site} {M : Pair} {N L k : ℕ} {c : ℝ}
    {allow : Pair → Pair → Prop} (a : Guard b ν w F B) (a' : Safe ν w F B)
    (hw : Fits w α D) (hp : Strict p) (hp' : Strict p') (hs : b.ok p)
    (l : Link K p z q) (hl : ScreenAt z α D) (r : Step ν K p' z' q' w.h w.cost)
    (hm : Permits (w.scheme allow) M) (hM : M.moment 2 ≤ w.drift) (hn : Near M p p' w.h)
    (hg : Buffered T S w.h) (hS : S.card ≤ L) (hL : (L:ℝ) ≤ w.cap)
    (hc : Built (w.scheme allow) (data q q' S) N k c) :
    Built (w.scheme allow) (data p p' T) (N+L) (k+w.k) (c+w.exceptional) := by
  have hnear : Near M z z' w.h := fun i => (hn i).trans (l.read r.link _)
  have hx := a.crowd (Mode.step hs l).1 r.physical hM hnear hg ((Nat.cast_le.mpr hS).trans hL)
  have hf : Fees z w.h w.tolerance :=
    fun S U i hU hi hs => (hl w.h hw.1 S U i hU hi hs).trans hw.2
  have he := exchange hm hn hp hp' l r.link hf (r.bound a'.one) hg hx hc
  exact he.weaken (Nat.add_le_add_left ((card_le_card hg.subset).trans hS) _) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
