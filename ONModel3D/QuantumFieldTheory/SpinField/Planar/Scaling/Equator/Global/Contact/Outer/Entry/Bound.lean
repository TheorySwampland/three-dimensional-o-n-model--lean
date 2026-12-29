module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform.Joint

/-! Strong face labels and finite ring labels give uniform record sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory UniqueCFT.Entropy
open Channel (Via)
open Plane (block layer)
open Plane.Bridge (Config)
open Reveal (seen)

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Redraw (flag)
open Recovery.Plane (ProjectionTransport)
open Recovery.Separation.Transfer (Square)

variable {Ξ E : Type*} {D JU JV : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E]

def FaceBound (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (π : ℕ → Ξ → Config)
    (G : Ξ → E) (A B P Q : ℕ → Finset Sweep.Site) (d : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : E → I) (f : ℕ → Config → I),
    (∀ i, MeasurableSet (a ⁻¹' {i})) ∧
    (∀ n i, MeasurableSet[seen (P n)] (f n ⁻¹' {i})) ∧
    (∀ i, Square ρ (fun n x => flag i (f n (π n x))) (fun x => flag i (a (G x)))) ∧
    ∀ᶠ n in atTop, ramp ν (A n) (B n) (P n) (Q n) (f n) d

def RingBound (ν : ProbabilityMeasure Config) (A B P Q : ℕ → Finset Sweep.Site) (d : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (p : ℕ → Config → I),
    (∀ n i, MeasurableSet[seen ↑(P n \ A n)] (p n ⁻¹' {i})) ∧
    ∀ᶠ n in atTop, bank ν (A n) (B n) (P n) (Q n) (p n) d

variable {ρ : Measure Ξ} {μ : Measure E} [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [Nonempty E]
    {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {G : Ξ → E}
    {A B P Q : ℕ → Finset Sweep.Site} {d ε : ℝ}

theorem compare (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure)
    (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ ν.toMeasure μ π G
      (fun n => seen (↑(A n ∪ B n) : Set Sweep.Site)ᶜ) D)
    (hr : ProjectionTransport ρ ν.toMeasure μ π G
      (fun n => seen ↑((P n \ A n) ∪ (Q n \ B n))) (JU ⊔ JV))
    (hu : ProjectionTransport ρ ν.toMeasure μ π G (fun n => seen ↑(P n \ A n)) JU)
    (hv : ProjectionTransport ρ ν.toMeasure μ π G (fun n => seen ↑(Q n \ B n)) JV)
    (hrepU : Represented ρ ν.toMeasure μ π G JU) (hrepV : Represented ρ ν.toMeasure μ π G JV)
    (hp : ∀ᶠ n in atTop, A n ⊆ P n ∧ B n ⊆ Q n ∧ Disjoint (P n) (Q n))
    (h₁ : FaceBound ρ ν π G A B P Q d) (h₂ : FaceBound ρ ν π G B A Q P d)
    (h₃ : RingBound ν A B P Q d) (h₄ : RingBound ν B A Q P d)
    (hd' : 0 < d) (hε : cost d ≤ ε) :
    ∃ u v : ℕ, ∀ᶠ i in atTop,
      ∃ ha : A i ⊆ P i, ∃ hb : B i ⊆ Q i, ∃ h : Disjoint (P i) (Q i),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ₀ := Plane.data ν
        let T := block m (layer n)
        Via (Fin u) (Fin v) ε (Mutual.finiteJoint μ₀ T (Plane.block_disjoint m (h.mono ha hb)))
          (Mutual.finiteJoint μ₀ T (Plane.block_disjoint m h)) := by
  obtain ⟨I,_,_,a,f,ha,hf,hh,h₁⟩ := h₁
  obtain ⟨J,_,_,b,r,hb,hr',hi,h₂⟩ := h₂
  obtain ⟨M,_,_,p,hmp,h₃⟩ := h₃
  obtain ⟨N,_,_,q,hmq,h₄⟩ := h₄
  obtain ⟨k,l,g,c,z,hmc,hmz,hg⟩ := uniform_both hπ hG hd hr hu hv hrepU hrepV hh hi ha hb
    (fun n i => Reveal.seen_le _ _ (hf n i)) (fun n j => Reveal.seen_le _ _ (hr' n j)) hd'
  let x : Config := XY.aligned
  let _ : Nonempty I := ⟨f 0 x⟩
  let _ : Nonempty J := ⟨r 0 x⟩
  let _ : Nonempty M := ⟨p 0 x⟩
  let _ : Nonempty N := ⟨q 0 x⟩
  let _ : Nonempty (Fin k) := ⟨c 0 x⟩
  let _ : Nonempty (Fin l) := ⟨z 0 x⟩
  refine ⟨Fintype.card (I × M × Fin k), Fintype.card (J × N × Fin l),?_⟩
  filter_upwards [hp,h₁,h₂,h₃,h₄,hg] with i ⟨hA,hB,h⟩ h₁' h₂' h₃' h₄' hg'
  refine ⟨hA,hB,h,?_⟩
  have ht := angular hA hB h hd'.le h₁' h₂' h₃' h₄' (hf i) (hr' i) (hmp i) (hmq i)
    (hmc i) (hmz i) g hg'
  exact ht.mono fun n hn => hn.mono fun m hm => (hm.mono hε).fin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
