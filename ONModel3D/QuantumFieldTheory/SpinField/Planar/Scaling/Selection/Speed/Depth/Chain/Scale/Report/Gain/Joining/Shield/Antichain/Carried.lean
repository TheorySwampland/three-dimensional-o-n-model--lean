module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Allowance

/-! The physical recurrence need only keep track of occupied positions. It induces the abstract stopping estimate with the true register at every generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}

open Turn.Draw (attached output empty)
variable {G : ℕ → Finset Site → ℝ → ℝ → Prop} {V : Finset Site}

def traced (A : Finset L.Index) (G : ℕ → Finset Site → ℝ → ℝ → Prop)
    (j : ℕ) (R : Register Site) (x z : ℝ) :=
  ∃ V, Tracks A j R V ∧ G j V x z

structure Carried (A : Finset L.Index) (H : ℝ) (E : ℕ → Objects)
    (cost : ℕ → Finset Site → ℝ) (N : ℕ) (B : ℝ) (G : ℕ → Finset Site → ℝ → ℝ → Prop) : Prop where
  finish : ∀ V x z, G N V x z → |x| ≤ B ∧ z = x
  split : ∀ j < N, ∀ V x z, G j V x z → (|x| ≤ B ∧ z = x) ∨
    let M := (V ∪ sites A j).image (index 0 m)
    ∃ (D : Objects) (f q : Marked → ℝ), z = q Draw.empty ∧
      x = ∑ p ∈ Draw.attached m H (E j) M, Draw.price p.1 *
        ((∏ X ∈ p.1, cost j X) * if p.1 ∈ packets H D then f p else 0) ∧
      ∀ p ∈ Draw.attached m H (E j) M, p.1 ∈ packets H D →
        G (j+1) (M ∪ Draw.output m p.2) (f p) (q p)

theorem Carried.transfers (h : Carried A H E cost N B G) :
    Transfers m H E cost N B (traced A G) where
  finish _ x z := by
    rintro ⟨V,_,hv⟩
    exact h.finish V x z hv
  split j hj R x z := by
    rintro ⟨V,hV,hv⟩
    rcases h.split j hj V x z hv with h₀|⟨D,f,q,hq,hx,hn⟩
    · exact .inl h₀
    right
    rw [hV.current]
    exact ⟨D,f,q,hq,hx,fun p hp hd => ⟨_,hV.advance p,hn p hp hd⟩⟩

theorem traced_initial (h : G 0 ∅ x z) : traced A G 0 (parentRegister A) x z :=
  ⟨∅,tracks A,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
