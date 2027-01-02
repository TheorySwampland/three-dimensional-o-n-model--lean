module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Border
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Row

/-! The separate point and template sums are the full equation in the measured label order, with the normalization acting only in the two lower rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}


variable {κ : Type} [Fintype κ] [MeasurableSpace κ]
    {a : (κ → ℝ) →L[ℝ] H} {b : H →L[ℝ] κ → ℝ}
    {d : (κ → ℝ) →L[ℝ] κ → ℝ} {p : (Fin 2 → ℝ) →L[ℝ] H}

local notation "A₀" => κ → ℝ
local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "R" => rest t a b d

theorem transfer (l : Fin 2 → κ → ℝ) (k : ℕ) (Y Z : ℤ → (X₀))
    {P U : ℤ → (A₀)}
    (hp : ∀ n, HasSum (fun j => Channel.coefficient t a b d j
      (pair (Y (n+offset k (j+1)))).1) (P n))
    (hu : ∀ n, HasSum (fun j : ℕ => b ((R^j) (p (pair (Y (n+offset k j))).2))) (U n))
    (hz : ∀ n, pair (Z n) = pair (borderBase l (Y n)) - (P n,0) + (U n,0)) :
    Laurent.Solves (offset k) (labeled (kernel t a b d p (normal l))) Y Z := by
  apply solved
  intro n
  rw [Function.comp_apply,hz,border_pair]
  have he (x y z : κ → ℝ) (w : Fin 2 → ℝ) :
      (x,w) - (y,0) + (z,0) = (x-y+z,w) :=
    Prod.ext rfl ((congrArg (· + (0 : Fin 2 → ℝ)) (sub_zero w)).trans (add_zero w))
  rw [he]
  exact row t a b d p (normal l) k (pair ∘ Y) hp hu n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
