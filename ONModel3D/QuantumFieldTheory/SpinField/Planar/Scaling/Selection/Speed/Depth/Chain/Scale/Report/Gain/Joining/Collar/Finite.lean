module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link

/-! Choose the outer box after seeing only the exterior test. Every
permitted interior test already fits in that box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open Recovery.Letter (Word)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open Reflect.Readout (Reads Represents expect)
open Carrier (extend restrict_extend)
open Division (Separates)

variable {A : Type} {w n N : ℕ} {S X Y : Finset Site} {x y : Word A N}
    {f g : (Site → A) → ℝ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {ε : ℝ}

theorem finite (hq : Trace.Strict q) (hn : n ≤ N)
    (hS : S ⊆ box N) (hs : box n \ box w ⊆ S) (hY : Y ⊆ box N)
    (hy : (Y : Set Site) ⊆ (box n : Set Site)ᶜ ∪ S) (hg : Reads Y g) :
    ∃ h : (Site → A) → ℝ, Reads S h ∧ ∀ {X : Finset Site} {f : (Site → A) → ℝ},
      (X : Set Site) ⊆ (box n : Set Site) ∪ S → Reads X f →
        |expect q (f*g) - expect q (f*h)| ≤ Carrier.discrepancy q (box_subset hn) (box w) := by
  let p := Carrier.splice q (box_subset hn) (box w)
  let G (u : Word A N) := g (extend u)
  have hp (u) : 0 < p u := mul_pos (hq _ _) (div_pos (hq _ _) (hq _ _))
  have hG (u) : G u ∈ Set.Icc (0:ℝ) 1 := ⟨hg.pos _,hg.unit _⟩
  let H := prediction (project hS) p G
  let h (u : Site → A) := H (S.restrict u)
  have hh (u) : h u ∈ Set.Icc (0:ℝ) 1 :=
    average_mem (fun z => (hp z).le) hG _
  have hread : Reads S h :=
    ⟨fun _ _ he => congrArg H (funext fun i => he i.val i.property),
      fun u => (hh u).1,fun u => (hh u).2⟩
  refine ⟨h,hread,?_⟩
  intro X f hx hf
  have hX : X ⊆ box N := by
    intro i hi
    exact (hx hi).elim (fun h => box_subset hn h) (fun h => hS h)
  have hm : Represents (fun u : Word A N => H (project hS u)) h := fun _ => rfl
  rw [← ((hf.table hX).mul (hg.table hY)).gross_eq,← ((hf.table hX).mul hm).gross_eq]
  exact (exchange (q := q) hn hS hs hY hx hf hy hg).compare hp
    (fun u => ⟨hf.pos _,hf.unit _⟩) hG (entries q (box N))

theorem separates (hq : Trace.Strict q) (hs : box n \ box w ⊆ S)
    (hd : ∀ N, ∀ hn : n ≤ N, Carrier.discrepancy q (box_subset hn) (box w) ≤ ε) :
    Separates q (box n) (box n : Set Site)ᶜ S ε := by
  intro Y g hy hg
  obtain ⟨N,hN,hV⟩ := ((eventually_ge_atTop n).and
    (StatisticalMechanics.eventually_subset_box (S ∪ Y))).exists
  obtain ⟨hS,hY⟩ := union_subset_iff.mp hV
  obtain ⟨h,hh,he⟩ := finite hq hN hS hs hY hy hg
  exact ⟨h,hh,fun hx hf => (he hx hf).trans (hd N hN)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
