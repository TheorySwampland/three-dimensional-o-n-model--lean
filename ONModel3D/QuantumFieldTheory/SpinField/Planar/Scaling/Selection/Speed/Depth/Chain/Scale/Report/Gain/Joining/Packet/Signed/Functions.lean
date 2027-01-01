module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Weight

/-! Normalize the signed orbit sums to probability readers inside the same strict subcell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Reference MeasureTheory Filter Critical Recovery.Smooth.Exterior QFTInfra.Foundation
open Recovery.Layer.Match Recovery.Letter.Restart.Symmetry
open Meet.Restart.Tagged.Omit
open scoped Topology Classical
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ a : ℝ} {W : Reader A}
  {φ : Group3 →* Equiv.Perm A}
open Stress

theorem signed_functions (hc : ConformalLaw μ Δ) (ho : SignedLaw μ)
    (ha : a < 1/2) (hw : Inside W a)
    (he : ∀ᵐ ω ∂μ.toMeasure, ∀ g b, (W.law (transform g ω)).mass ((φ g).symm b) =
      (W.law ω).mass b) :
    ∃ P : ℕ → Reader A,
      (∀ n b, ∃ X : Sphere.Row, X.localCell ∧ ∀ ω, ((P n).law ω).mass b = X.apply ω) ∧
      (∀ n g ω b, ((P n).law (transform g ω)).mass ((φ g).symm b) = ((P n).law ω).mass b) ∧
      ∀ᵐ ω ∂μ.toMeasure, ∀ b, Tendsto (fun n => ((P n).law ω).mass b) atTop
        (𝓝 ((W.law ω).mass b)) := by
  obtain ⟨Y,hY,hp,hs,ht⟩ := signed_weights hc ho hw he
  let Z (n : ℕ) (ω : Field 2) := ∑ b, Y n b ω
  have hn (n b ω) : 0 < Y n b ω := lt_of_lt_of_le (by positivity) (hp n b ω)
  have hz (n : ℕ) (ω b) : 1/((n:ℝ)+1) ≤ Z n ω :=
    (hp n b ω).trans (Finset.single_le_sum (f := fun c => Y n c ω)
      (fun c _ => (hn n c ω).le) (Finset.mem_univ b))
  have hz' (n ω) : 0 < Z n ω := by
    obtain ⟨b⟩ := (W.law ω).nonempty
    exact lt_of_lt_of_le (by positivity) (hz n ω b)
  let L (n : ℕ) (ω : Field 2) : Law A := {
    mass := fun b => Y n b ω / Z n ω
    positive := fun b => div_pos (hn n b ω) (hz' n ω)
    total := by rw [← Finset.sum_div]; exact div_self (hz' n ω).ne' }
  have hr (n b) : ∃ X : Sphere.Row, X.localCell ∧ ∀ ω, (L n ω).mass b = X.apply ω := by
    apply Cylinder.row _ ha
    let r := fun x : A → ℝ => x b / max (1/((n:ℝ)+1)) (∑ c, x c)
    have hr : Continuous r := (continuous_apply b).div
      (continuous_const.max (continuous_finsetSum _ fun c _ => continuous_apply c))
      (fun _ => (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne')
    have hy := Cylinder.compose (hY n) hr
    have heq : (fun ω => (L n ω).mass b) = fun ω => r (fun c => Y n c ω) := by
      funext ω
      change Y n b ω / Z n ω = Y n b ω / max (1/((n:ℝ)+1)) (Z n ω)
      rw [max_eq_right (hz n ω b)]
    exact heq.symm ▸ hy
  let P (n : ℕ) : Reader A := {
    law := L n
    measurable := fun b => by
      obtain ⟨X,_,hx⟩ := hr n b
      exact (funext hx).symm ▸ X.continuous_apply.measurable }
  refine ⟨P,hr,fun n g ω b => ?_,?_⟩
  · have hu : Z n (transform g ω) = Z n ω :=
      Fintype.sum_equiv (φ g) _ _ fun c => by
        simpa only [Equiv.symm_apply_apply] using hs n g ω (φ g c)
    change Y n ((φ g).symm b) (transform g ω) / Z n (transform g ω) = Y n b ω / Z n ω
    rw [hs,hu]
  · filter_upwards [ht] with ω hu b
    have hv : Tendsto (fun n => Z n ω) atTop (𝓝 (Fintype.card Group3:ℝ)) := by
      simpa only [← Finset.mul_sum,Law.total,mul_one] using
        tendsto_finsetSum Finset.univ fun c _ => hu c
    have hc' : (Fintype.card Group3:ℝ) ≠ 0 := by positivity
    have hdiv := (hu b).div hv hc'
    rw [mul_div_cancel_left₀ _ hc'] at hdiv
    exact hdiv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
