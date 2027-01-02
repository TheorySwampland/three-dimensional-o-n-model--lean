module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Wall
import Mathlib.Tactic.Linarith

/-! The observation on a previously visited shell is available in the later prior. This includes the original fine test and the coarsened reporting word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

open Shield.Lattice (Scene Query axis MeshScale)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)

variable [Fintype I] {ℓ : ℕ} {b : Site} {σ : Sensor L}
    {g : Menu ν m N η χ c₀} {i : Position d} {c : Chart m n H t p d}

namespace Chart

open Chain.Scale.Report.Gain
open Shield.Lattice (centerAt)
open Shield.Raw.Gate (Under)
variable {x : Site} {T : Finset Site}

open Shield.Cascade.Placement (shell)
open Shield.Lattice (Space)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {j : Position d} {y : Space}

open Shield.Raw (Evidence)
open Shield.Raw.Gate (ringLetters Recorded)
open Shield.Layer (Scope)
open Shield.Layer.Sensor (board)

variable {B U : Type} {b₀ : U → B} {f : c.RingScene ℓ k i₀ g.R j σ}

def kept (m n k i₀ ℓ : ℕ) {L : Layout m} (p : I → Spot) (d : I → ℕ) (t : ℝ)
    (σ : Sensor L) (b₀ : U → B) (i : Position d) : Scope (board σ b₀) :=
  (ruler m n k i₀).reserve ℓ σ b₀ (exterior p d t i)

theorem kept_fine [Nonempty U]
    (h : Scheme g H t θ) (hp : Wide p) (hne : i ≠ j) (ho : j.2.val ≤ i.2.val)
    (f : c.RingScene ℓ k i₀ g.R j σ)
    (hT : (T : Set Site) ⊆ Division.center n ⁻¹' annuli p t d j)
    {X : (Site → B) → ℝ} (hx : DependsOn X (T : Set Site)) :
    Recorded (Λ := L.region) (kept m n k i₀ ℓ p d t σ b₀ i).read
      (fun y => X (b₀ ∘ L.atom (k+1+i₀) y.2)) := by
  apply (ruler m n k i₀).test_saved b₀ hx
  intro x hx' hu
  let a : L.Index := Sum.inr ⟨(k+1+i₀,x),hu⟩
  have ha : (ruler m n k i₀).center L a = Division.center n x :=
    c.at_base k i₀ x
  apply (ruler m n k i₀).holds_at f (x := a) ?_ ?_
  · intro y hy
    rw [ha] at hy
    have he : (ruler m n k i₀).side (L.level a) = c.a 0 := c.at_raw_level k i₀ 0
    rw [he] at hy
    exact previous hp h.large hne ho (fine_cell h c (hT hx') hy)
  · change k+1+i₀+1 ≤ rawLevel k i₀ (c.depth j)
    unfold rawLevel
    omega
  rw [ha]
  have hr := inner_site h c k i₀ (hT hx')
  dsimp only at hr
  have hv := c.at_base k i₀ x
  simp only [rawLevel,Nat.add_zero] at hv
  rw [hv] at hr
  rw [MeshScale.axis_eq,mul_one]
  exact ((le_add_of_nonneg_right (half_pos ((ruler m n k i₀).positive _)).le).trans hr).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ((ruler m n k i₀).positive _).le)

theorem kept_letters [Nonempty U]
    (h : Scheme g H t θ) (hp : Wide p) (hne : i ≠ j) (ho : j.2.val ≤ i.2.val)
    (f : c.RingScene ℓ k i₀ g.R j σ) :
    (Evidence.record (ringLetters L b₀ (k+1+c.level i₀ j) (shell (c.u j) (c.z j)))).Adds
      (kept m n k i₀ ℓ p d t σ b₀ i).read := by
  apply (ruler m n k i₀).letters_add σ b₀
  intro x hx hu
  let a : L.Index := Sum.inr ⟨(k+1+c.level i₀ j,x),hu⟩
  have ha : (ruler m n k i₀).side (L.level a) = c.a (c.depth j) := c.at_raw_level k i₀ _
  have he : (ruler m n k i₀).center L a = axis (c.a (c.depth j)) x := by
    rw [MeshScale.center,ha]
    rfl
  obtain ⟨hd,hy⟩ := near_letter h c hx
  apply (ruler m n k i₀).holds_at f (x := a) le_rfl ?_
  · intro y hv
    rw [he,ha] at hv
    have ht : 4 ≤ t := by linarith only [h.large]
    exact previous hp h.large hne ho (hy.near ht (hv.trans (by
      linarith only [c.ample h.wide j,c.positive (c.depth j)])))
  rw [he,c.at_raw_level,MeshScale.axis_eq,mul_one]
  exact hd

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
