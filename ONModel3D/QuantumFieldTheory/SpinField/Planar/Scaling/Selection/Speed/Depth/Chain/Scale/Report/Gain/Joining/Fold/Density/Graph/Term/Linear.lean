module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Operation
import Mathlib.Tactic.Ring

/-! The same projected color identity passes through an opening at every individual signed layer. A different temporal normalization is permitted on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning Weight)
open Flow.Room (tag)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled} {α : Wide}

open Fold.Time (Timed Placed)
variable {r r' : ℕ} {ι : Type} [Fintype ι] {o : F.Tables}
    {τ σ : ℝ} {j : ℤ} {T : F.Tables} {c : Fin r'}
    {E₀ E : ι → F.Quantity o (Frame.Place r)} {Y₀ Y : F.Quantity o (Frame.Place r')}
    {K : F.Quantity o (Pair F)}
    {d e : Sphere → ℝ} {u : ι → ℝ} {k : ι → Fin r}
    {h₀ : ∀ i, Placed τ (E₀ i)} {h : ∀ i, Placed τ (E i)}
    {g₀ : Placed σ Y₀} {g : Placed σ Y}

def Projects (T : F.Tables) (α : Wide) (j : ℤ) (d e : Sphere → ℝ)
    (u : ι → ℝ) (k : ι → Fin r) (c : Fin r')
    (h : ∀ i, Placed τ (E i)) (g : Placed σ Y) : Prop :=
  ∀ p : Hulled, ∑ i, (d p.2 * row (h i) T α j (k i) p) * u i = e p.2 * row g T α j c p

theorem Projects.scaled (h₁ : Projects T α j d e u k c h g) (p : Hulled)
    (a b t : ℝ) :
    ∑ i, (d p.2 * (a * (row (h i) T α j (k i) p * b * t))) * u i =
      e p.2 * (a * (row g T α j c p * b * t)) := by
  refine Eq.trans (b := a * ((∑ i,
      (d p.2 * row (h i) T α j (k i) p) * u i) * b * t)) ?_ ?_
  · rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h₁]
  ring

theorem Projects.scale (h₁ : Projects T α j d e u k c h g) (p : Hulled) (a : ℝ) :
    ∑ i, (d p.2 * (a * row (h i) T α j (k i) p)) * u i = e p.2 * (a * row g T α j c p) := by
  simpa only [mul_one] using h₁.scaled p a 1 1

theorem Projects.opening (h₁ : Projects T α j d e u k c h₀ g₀)
    (h₂ : Projects T α j d e u k c h g) (hK : K.weight = Weight.one)
    (he₀ : ∀ i, (E₀ i).weight = F.placed r) (hy₀ : Y₀.weight = F.placed r')
    (he : ∀ i, (E i).weight = F.placed r) (hy : Y.weight = F.placed r') (m : Choice F) :
    Projects T α j d e u k c (fun i => Time.opening (h₀ i) (h i) hK m)
      (Time.opening g₀ g hK m) := by
  intro p
  rcases m with _ | (_ | ⟨q,b⟩)
  · rw [opening_none _ _ _ hy₀]
    refine Eq.trans ?_ (h₁.scale p _)
    exact Finset.sum_congr rfl fun i _ => by rw [opening_none _ _ _ (he₀ i)]
  · rw [opening_drop _ _ _ hy]
    refine Eq.trans ?_ (h₂.scale (dropped F p) _)
    exact Finset.sum_congr rfl fun i _ => by rw [opening_drop _ _ _ (he i)]; rfl
  rw [opening_pair _ _ _ hy]
  refine Eq.trans ?_ (h₂.scaled (separate F q b p) _ _ _)
  exact Finset.sum_congr rfl fun i _ => by rw [opening_pair _ _ _ (he i)]; rfl

theorem opened_weight {Z : F.Quantity o (Frame.Place r)} (hz : Z.weight = F.placed r)
    (hK : K.weight = Weight.one) (n : ℕ) :
    (F.opened Z K hK n).weight = F.placed r := by
  cases n
  · exact hz
  rfl

theorem Projects.opened (h₁ : Projects T α j d e u k c h₀ g₀)
    (hK : K.weight = Weight.one) (he₀ : ∀ i, (E₀ i).weight = F.placed r)
    (hy₀ : Y₀.weight = F.placed r') (n : ℕ) :
    Projects T α j d e u k c (fun i => Time.opened (h₀ i) hK n)
      (Time.opened g₀ hK n) := by
  induction n with
  | zero => exact h₁
  | succ n ih =>
    intro p
    have ht := h₁.opening ih hK he₀ hy₀ (fun i => opened_weight (he₀ i) hK n)
      (opened_weight hy₀ hK n)
    simp only [row,Time.opened,added_apply,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => ht m p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
