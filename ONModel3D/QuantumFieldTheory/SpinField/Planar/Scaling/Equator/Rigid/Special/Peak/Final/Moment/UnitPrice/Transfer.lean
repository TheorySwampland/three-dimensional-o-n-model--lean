module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spend a prescribed small power of the common scale in passing to a true derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Source.Lattice (Window)
open Source.Expansion (affine)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {n : ℕ}

open Source.Expansion (Series)
open Moment.Interpolate (Controlled)
variable {γ ε j κ Q Z η : ℝ}

def Transfer (κ j η K A : ℝ) :=
  ∀ {F : Frame} {w : Window} {a U C D : ℝ} {f g ω : Point 2 → ℝ}
    {J : Site → ℝ} {i : Fin 3},
    0 < F.ρ → IsBoundedObservable F.A → CompactSource f → CompactSource g →
    2000 ≤ U → 0 ≤ C → C ≤ U^j → U^(-(4:ℝ)) ≤ D →
    Series K (partition F f g) → Controlled C κ (weighted F w a f ω J i g) →
    (∀ t ∈ Icc (0:ℝ) (1/2), |change F w a f ω J i g t| ≤ D) →
    |derivative F w a f ω J i g| ≤ A*D*U^η

theorem transfer (hp : 0 < κ) (hj : 0 ≤ j) (he : η ∈ Ioc (0:ℝ) 1) (hK : 1 ≤ K) :
    ∃ A ≥ (1:ℝ), Transfer κ j η K A := by
  let ε := η/(j+5)
  have hε : ε ∈ Ioo (0:ℝ) 1 := by
    unfold ε
    exact ⟨div_pos he.1 (by positivity), (div_lt_one (by positivity)).mpr
      (by linarith only [hj,he.2])⟩
  obtain ⟨A,hA,ha⟩ := estimate hp hε hK

  refine ⟨A,hA,?_⟩
  intro F w a U C D f g ω J i hρ hB hf hg hU hc hc' hd hm hu hr
  have hp' : 0 < U := by linarith only [hU]
  have hD := (rpow_pos_of_pos hp' _).trans_le hd
  have hl := enlarge hu (le_add_of_nonneg_right hD.le)
  have hs : 0 < C+D := by positivity
  have hv := ha hρ hB hf hg hs.le
    (show D/(C+D) ∈ Ioc (0:ℝ) 1 from ⟨div_pos hD hs,(div_le_one hs).mpr
      (le_add_of_nonneg_left hc)⟩) hm hl (fun t ht =>
        (hr t ht).trans_eq (mul_div_cancel₀ _ hs.ne').symm)
  have ht := ratio hU hc hc' hj hd hε.1
  rw [show (j+5)*ε = η from mul_div_cancel₀ _ (by positivity)] at ht
  exact hv.trans ((mul_assoc ..).trans_le ((mul_le_mul_of_nonneg_left ht
    (zero_le_one.trans hA)).trans_eq (mul_assoc ..).symm))

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
