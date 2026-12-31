module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Image

/-! Project a local posterior to a smaller finite record. Neither the
observation values nor the sets of records need coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset hiding expect
open UniqueCFT.Report PowerSeries
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Letter (Word)
open scoped Classical

variable {X Y Z I : Type} [Fintype X] [Fintype Y] {q : Law Y} {v : Y → I}

theorem image {p : Law X} {u : X → Y} (hu : Image p q u) (v : Y → I)
    (f g : Y → ℝ) (x : X) (n : ℕ) :
    response p (v ∘ u) n (f ∘ u) (g ∘ u) x = response q v n f g (u x) := by
  have he (a : Y → ℝ) : raw p (v ∘ u) (f ∘ u) (a ∘ u) x = raw q v f a (u x) := by
    ext i
    rw [raw_coeff,raw_coeff,← hu.fibre v (fun y => a y*f y^i)]
    rfl
  exact congrArg (coeff n) (congrArg₂ (fun r s : PowerSeries ℝ => r*s⁻¹) (he g) (he 1))

variable {m n N d k : ℕ} {b : X → Z} {p : Law (Word X N)}
    {h : box n ⊆ box N} {ε M D ρ : ℝ} {f g : Y → ℝ} {u : Word X N → Y}

theorem project (hs : Shield p b m h ε)
    (hu : Image p q u)
    (ht : Sees (terminal b) (v ∘ u)) (hi : Sees (v ∘ u) (innerOutput b h))
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^(2^d*k))
    (hM : 0 < M) (hD : 0 < D)
    (hf : ∀ y, |f y| ≤ M) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (f ∘ u))
    (hg : ∀ y, |g y| ≤ D) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (g ∘ u)) :
    Moment p k (loss d*(2*ρ)*D*M^d)
      (fun x => response p (terminal b) d (f ∘ u) (g ∘ u) x -
        response q v d f g (u x)) := by
  simp_rw [← image hu v f g]
  exact localize hs ht hi hk hρ hε hM hD (fun x => hf (u x)) ha (fun x => hg (u x)) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
