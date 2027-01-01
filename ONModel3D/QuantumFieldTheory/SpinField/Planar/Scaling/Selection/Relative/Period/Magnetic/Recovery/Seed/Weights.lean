module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Replace

/-! Superposition of panels uses the same real coefficients before and after evaluating each exterior probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {I : Type} {C : Layout F q u X.card}
    (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (J → Mass F q))

theorem superpose (r : Finset I) (p : I → ℝ) (w : I → (↥X → J) → Jet ℂ n)
    (a : (↥X → J) → Jet ℂ n) (ha : ∀ z, a z = ∑ i ∈ r, p i • w i z)
    (V : I → Values n (Mass F u))
    (hv : ∀ i ∈ r, pair (P O) (V i) = pair (P O) (panel η hA hq U C (w i))) :
    pair (P O) (∑ i ∈ r, p i • V i) = pair (P O) (panel η hA hq U C a) := by
  have he : pair (P O) (∑ i ∈ r, p i • V i) =
      ∑ i ∈ r, p i • pair (P O) (panel η hA hq U C (w i)) := by
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro L
    rw [map_sub,sub_eq_zero,← probe_apply,map_sum,map_sum]
    exact sum_congr rfl fun i hi => by rw [map_smul,map_smul,probe_apply,hv i hi]
  rw [he]
  simp only [panel,pair_vector,ha,sum_mul,Finset.smul_sum,smul_mul_assoc]
  rw [sum_comm]

theorem equal_tests {Q : Probes n F q} {x y : Values n (Mass F q)}
    (h : x - y ∈ kernel Q) {o : Family} (ho : Exterior F q o) :
    pair (Q o) x = pair (Q o) y := by
  have he := mem_kernel.mp h o ho
  rwa [pair_sub,sub_eq_zero] at he

theorem weighted_sum (r : Finset I) (x y : I → Values n (Mass F u))
    (p : I → ℝ) (h : ∀ i ∈ r, x i - y i ∈ kernel P) :
    (∑ i ∈ r, p i • x i) - ∑ i ∈ r, p i • y i ∈ kernel P := by
  rw [← sum_sub_distrib]
  exact (kernel P).sum_mem fun i hi => by rw [← smul_sub]; exact (kernel P).smul_mem _ (h i hi)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
