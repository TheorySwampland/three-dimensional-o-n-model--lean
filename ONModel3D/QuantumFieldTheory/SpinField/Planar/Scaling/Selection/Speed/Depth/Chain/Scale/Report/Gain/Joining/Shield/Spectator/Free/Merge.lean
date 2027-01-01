module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Forest
import Mathlib.Tactic.Positivity

/-! Merge disjoint magnetic sources while retaining both bounds on their product. The same edge price can also cover the exterior measurement at the roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Zoom (lens lens_limit lens_grows point_bound)
open Mobius.Table (zoom unit word clean_induction)
open Stress.Geometry (radius_smul)
open MvPolynomial (X smul_eq_C_mul)
variable {v c : Point 2} {R r : ℝ}

open Mobius.Table (coef clean_mono clean_tab inner_ball inner_mono cut mark run)
open Mobius.Table.Power (Works)
open Eliminate (low Label)
variable {a b P A₀ : ℝ} {m n : ℕ} {sys : Letter.Packet.Field.Radial.System Q Δ}


open Diagram.Forest (subtree children roots length)
open Mobius.Table (kids_eq kids_inside kids_apart extent_pos extent_le)
variable {C L : ℝ} {b : ℕ} {j : Branch s}

def Joint (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (T : Table) (c : Point 2) (r M N : ℝ) : Prop :=
  T ∈ Clean (Ball c r) ∧ Moved hν S p Q Δ T c r M ∧ Replaced hν S p Q T (Ball c r) N

def Merges (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (Δ C : ℝ) : Prop :=
  ∀ {ι : Type} (I : Finset ι) (v : ι → Point 2) (r M N : ι → ℝ) (T : ι → Table)
    {c : Point 2} {R : ℝ}, 0 < R → (∀ i ∈ I, 0 < r i) → (∀ i ∈ I, 0 ≤ N i) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ball (v i) (r i)) (Ball (v j) (r j))) →
    (∀ i ∈ I, Ball (v i) (r i) ⊆ Ball c R) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 200*(r i + r j) < QFTInfra.Foundation.radius (v i - v j)) →
    (∀ i ∈ I, QFTInfra.Foundation.radius (v i - c) ≤ R/4) → (∀ i ∈ I, 64*r i ≤ R) →
    (∀ i ∈ I, Joint hν S p Q Δ (T i) (v i) (r i) (M i) (N i)) →
    Joint hν S p Q Δ (∏ i ∈ I, T i) c R (C^I.card * ∏ i ∈ I, M i)
      (C^I.card * ∏ i ∈ I, N i)

theorem merges (hν : IsFreeBoundaryState betaChi ν) (hQ : Q ∈ clusterLaws ν S p)
    (Δ C₀ : ℝ) : ∃ C ≥ (1:ℝ), C₀ ≤ C ∧ Merges hν S p Q Δ C := by
  obtain ⟨K,hK,h⟩ := Table.branch_set hν
  let C := max 1 (max C₀ K)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  intro ι I v r M N T c R hR hr hn hd hf hs h₁ h₂ ht
  obtain ⟨hm,hc⟩ := h hQ I v r M T hR hr (fun i hi => (ht i hi).1) hs h₁ h₂
    (fun i hi => (ht i hi).2.1)
  refine ⟨hc,hm.mono ?_,(Replaced.prod I hd (fun i hi => (ht i hi).2.2)).mono
    (Set.iUnion₂_subset hf) ?_⟩
  · have hk : K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK.le hk _)
      (prod_nonneg fun i hi => (ht i hi).2.1.nonneg (hr i hi) hQ)
  exact le_mul_of_one_le_left (prod_nonneg hn) (one_le_pow₀ hC)

theorem Joint.mono (h : Joint hν S p Q Δ T c r M N) (hm : M ≤ D) (hn : N ≤ H) :
    Joint hν S p Q Δ T c r D H :=
  ⟨h.1,h.2.1.mono hm,h.2.2.mono Set.Subset.rfl hn⟩

def Starts (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (Δ L : ℝ) : Prop :=
  ∀ d v r, 0 < r → Joint hν S p Q Δ (r^Δ • X (d,v)) v r L L

theorem starts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ) (L₀ : ℝ) :
    ∃ L ≥ (1:ℝ), L₀ ≤ L ∧ Starts hν S p Q Δ L := by
  obtain ⟨K,hK,hk⟩ := atom hν hS hp hw hQ hU
  obtain ⟨M,_,hm⟩ := Table.leg_moved hν hS hp hw hQ hU
  let L := max K (max L₀ M)
  have hl : K ≤ L := le_max_left _ _
  have hm' : M ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hK.trans hl,(le_max_left _ _).trans (le_max_right _ _),fun d v r hr => ?_⟩
  have hz : QFTInfra.Foundation.radius (v-v) = 0 := by rw [sub_self,Table.radius_zero]
  refine ⟨Submodule.smul_mem _ _ ?_,(hm d v v r hr (by rw [hz]; positivity)).mono hm',
    (hk d v r hr).mono Set.Subset.rfl hl⟩
  rw [show (X (d,v) : Table) = word {(d,v)} by rw [Table.word,prod_singleton]]
  refine Table.clean_word (fun i hi => ?_) (by simp)
  rw [mem_singleton.mp hi]
  exact hz.trans_lt hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
