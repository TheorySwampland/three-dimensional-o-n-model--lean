module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Angular

/-! Strong face labels and finite labels on the two rings give fixed
record sizes for all sufficiently late thermal rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry

open MeasureTheory Filter Recovery.Separation.Transfer
open StatisticalMechanics.PhaseDiagram
open Opening (ProjectionTransport)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer
open Equator.Contact.Outer.Redraw (flag)
open Surface.Plane.Arm.Collar.Entry (Represented projected_label)
open UniqueCFT.Entropy
open Equator.Contact.Outer.Channel (Via)
open Equator.Contact.Outer.Entry (ramp bank angular cost)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Equator.Plane (block layer)

variable {Ξ E : Type*} {D JU JV : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E]

def FaceBound (ρ : Measure Ξ) (β : ℕ → Length.Band) (π : ℕ → Ξ → Config)
    (G : Ξ → E) (A B P Q : ℕ → Finset Sweep.Site) (d : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : E → I) (f : ℕ → Config → I),
    (∀ i, MeasurableSet (a ⁻¹' {i})) ∧
    (∀ n i, MeasurableSet[seen (P n)] (f n ⁻¹' {i})) ∧
    (∀ i, Square ρ (fun n x => flag i (f n (π n x))) (fun x => flag i (a (G x)))) ∧
    ∀ᶠ n in atTop, ramp (XY.freeState (β n)) (A n) (B n) (P n) (Q n) (f n) d

def RingBound (β : ℕ → Length.Band) (A B P Q : ℕ → Finset Sweep.Site) (d : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (p : ℕ → Config → I),
    (∀ n i, MeasurableSet[seen ↑(P n \ A n)] (p n ⁻¹' {i})) ∧
    ∀ᶠ n in atTop, bank (XY.freeState (β n)) (A n) (B n) (P n) (Q n) (p n) d

variable {ρ : Measure Ξ} {μ : Measure E} [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [Nonempty E]
    {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {G : Ξ → E}
    {A B P Q : ℕ → Finset Sweep.Site} {d ε : ℝ}

theorem compare (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ β μ π G
      (fun n => seen (↑(A n ∪ B n) : Set Sweep.Site)ᶜ) D)
    (hr : ProjectionTransport ρ β μ π G
      (fun n => seen ↑((P n \ A n) ∪ (Q n \ B n))) (JU ⊔ JV))
    (hu : ProjectionTransport ρ β μ π G (fun n => seen ↑(P n \ A n)) JU)
    (hv : ProjectionTransport ρ β μ π G (fun n => seen ↑(Q n \ B n)) JV)
    (hrepU : Represented ρ β μ π G JU) (hrepV : Represented ρ β μ π G JV)
    (hp : ∀ᶠ n in atTop, A n ⊆ P n ∧ B n ⊆ Q n ∧ Disjoint (P n) (Q n))
    (h₁ : FaceBound ρ β π G A B P Q d) (h₂ : FaceBound ρ β π G B A Q P d)
    (h₃ : RingBound β A B P Q d) (h₄ : RingBound β B A Q P d)
    (hd' : 0 < d) (hε : cost d ≤ ε) :
    ∃ u v : ℕ, ∀ᶠ i in atTop,
      ∃ ha : A i ⊆ P i, ∃ hb : B i ⊆ Q i, ∃ h : Disjoint (P i) (Q i),
      ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        let μ₀ := Equator.Plane.data (XY.freeState (β i))
        let T := block m (layer n)
        Via (Fin u) (Fin v) ε (Mutual.finiteJoint μ₀ T (Equator.Plane.block_disjoint m (h.mono ha hb)))
          (Mutual.finiteJoint μ₀ T (Equator.Plane.block_disjoint m h)) := by
  obtain ⟨I,_,_,a,f,ha,hf,hh,h₁⟩ := h₁
  obtain ⟨J,_,_,b,r,hb,hr',hi,h₂⟩ := h₂
  obtain ⟨M,_,_,p,hmp,h₃⟩ := h₃
  obtain ⟨N,_,_,q,hmq,h₄⟩ := h₄
  obtain ⟨k,l,g,c,z,hmc,hmz,hg⟩ := uniform_both hπ hG hd hr hu hv hrepU hrepV hh hi ha hb
    (fun n i => Equator.Contact.Outer.Entry.Reveal.seen_le _ _ (hf n i)) (fun n j => Equator.Contact.Outer.Entry.Reveal.seen_le _ _ (hr' n j)) hd'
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry
end
