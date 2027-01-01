module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Law

/-! Take the algebraic sum of the three marked responses before taking Taylor coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer (Reads Values)

abbrev Reading := ℝ → Root → Values → ℝ

def Represents (F : Frame κ) (u r : ℝ) (a₀ : Wide) (c : ℝ)
    (D : ℝ → Operator) (L : Reading) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∀ {X : Finset Site} {p : Root}, Carrier F u r X p.2.2 →
    IsMark p.2.2 p.2.1 → a₀.val ≤ p.1.val →
    ∀ (f : Table.Map Flow.Family) (V : Values), Reads F u r X false p.1 f c V →
      Slot.price F p.1.val p.2.2 * D t f p = Transfer.amount c p.2.2 * L t p V

def Realizes (F : Frame κ) (u r : ℝ) (a₀ : Wide) (c : ℝ) (L : Reading) : Prop :=
  ∃ D : ℝ → Operator, AnalyticAt ℝ D 0 ∧ (∀ t, Law F u r a₀ (D t)) ∧ Represents F u r a₀ c D L

namespace Realizes

variable {L M : Reading}

theorem add (h : Realizes F u r a₀ c L) (k : Realizes F u r a₀ c M) :
    Realizes F u r a₀ c (fun t p V => L t p V + M t p V) := by
  obtain ⟨D,hD,h₁,h₂⟩ := h
  obtain ⟨E,hE,h₃,h₄⟩ := k
  refine ⟨fun t => D t + E t,hD.add hE,fun t => (h₁ t).add (h₃ t),?_⟩
  unfold Represents at *
  filter_upwards [h₂,h₄] with t hd he X p hw hm ha f V hv
  change _ * (D t f p + E t f p) = _
  rw [mul_add,hd hw hm ha f V hv,he hw hm ha f V hv,mul_add]

theorem scale (h : Realizes F u r a₀ c L) {z : ℝ → ℝ} (hz : AnalyticAt ℝ z 0) :
    Realizes F u r a₀ c (fun t p V => z t * L t p V) := by
  obtain ⟨D,hD,h₁,h₂⟩ := h
  refine ⟨fun t => z t • D t,hz.smul hD,fun t => (h₁ t).smul _,?_⟩
  unfold Represents at *
  filter_upwards [h₂] with t hd X p hw hm ha f V hv
  change _ * (z t * D t f p) = _
  rw [mul_left_comm,hd hw hm ha f V hv,mul_left_comm]

theorem sum {ι : Type} [Fintype ι] {L : ι → Reading}
    (h : ∀ i, Realizes F u r a₀ c (L i)) :
    Realizes F u r a₀ c (fun t p V => ∑ i, L i t p V) := by
  unfold Realizes at h
  choose D hD h₁ h₂ using h
  refine ⟨fun t => ∑ i, D i t,Finset.analyticAt_fun_sum _ (fun i _ => hD i),
    fun t => Law.sum _ fun i _ => h₁ i t,?_⟩
  unfold Represents at *
  filter_upwards [eventually_all.mpr h₂] with t hd X p hw hm ha f V hv
  change _ * Table.eval p ((∑ i, D i t) f) = _
  simp only [_root_.sum_apply,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hd i hw hm ha f V hv

end Realizes

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
