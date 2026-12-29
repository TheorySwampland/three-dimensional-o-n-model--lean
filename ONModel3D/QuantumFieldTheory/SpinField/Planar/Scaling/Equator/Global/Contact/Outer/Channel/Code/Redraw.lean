module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Transition

/-! The deterministic labels and independent conditional redraws are
realized by two local finite channels. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {I J U V K L : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
  [DecidableEq K] [DecidableEq L]

private theorem registered_identity (H : U × V → Matrix (I × J) (I × J) ℝ) :
    registeredBlocks (fun _ => 1) (fun _ => 1) H = Redraw.block H := by
  simp only [registeredBlocks_eq_block, one_kronecker_one, Matrix.one_mul, transpose_one, Matrix.mul_one]

theorem stochastic_block (a : K → U → ℝ) (b : L → V → ℝ)
    (ha : ∀ k u, 0 ≤ a k u) (hb : ∀ l v, 0 ≤ b l v)
    (hsa : ∀ u, ∑ k, a k u = 1) (hsb : ∀ v, ∑ l, b l v = 1)
    (H : U × V → Matrix (I × J) (I × J) ℝ) :
    ((stochasticRecord (I := I) a ha hsa).tensor (stochasticRecord (I := J) b hb hsb)).map
        (Redraw.block H) =
      Redraw.block (fun kl => ∑ u, ∑ v, (a kl.1 u * b kl.2 v) • H (u,v)) := by
  simpa only [registered_identity] using stochastic_blocks a b ha hb hsa hsb H

theorem redraw_channels (a : U → K) (b : V → L) {p r : U × V → ℝ}
    {pu : U → ℝ} {pv : V → ℝ}
    {H : U × V → Matrix (I × J) (I × J) ℝ}
    (hp : ∀ x, 0 ≤ p x) (hu : ∀ u, 0 ≤ pu u) (hv : ∀ v, 0 ≤ pv v)
    (hr : ∀ x, p x = pu x.1 * pv x.2 * r x)
    (hH : ∀ x, (H x).PosSemidef) (ht : ∀ x, (H x).trace = 1) (u₀ : U) (v₀ : V)
    (G : K × L → Matrix (I × J) (I × J) ℝ) (g : K × L → ℝ) :
    let f := Prod.map a b
    let δ := 2 * (∑ x, p x * (∑ i, ∑ j, |H x i j - G (f x) i j|)) +
      2 * (∑ x, pu x.1 * pv x.2 * |r x - g (f x)|)
    let τ := Redraw.block (fun x => p x • H x)
    let τ₀ := Redraw.block (Redraw.weighted f p H)
    ∃ (ea : Channel (I × U) (I × K)) (eb : Channel (J × V) (J × L))
      (da : Channel (I × K) (I × U)) (db : Channel (J × L) (J × V)),
      (ea.tensor eb).map τ = τ₀ ∧ Close δ τ ((da.tensor db).map τ₀) := by
  intro f δ τ τ₀
  let F (k : K) (u : U) : ℝ := if k = a u then 1 else 0
  let B (l : L) (v : V) : ℝ := if l = b v then 1 else 0
  have hF (k : K) (u : U) : 0 ≤ F k u := by dsimp [F]; split_ifs <;> simp
  have hB (l : L) (v : V) : 0 ≤ B l v := by dsimp [B]; split_ifs <;> simp
  have hsF (u : U) : ∑ k, F k u = 1 := by simp [F]
  have hsB (v : V) : ∑ l, B l v = 1 := by simp [B]
  refine ⟨stochasticRecord F hF hsF,stochasticRecord B hB hsB,
    stochasticRecord (Redraw.conditional a pu u₀) (Redraw.conditional_nonneg a hu u₀)
      (Redraw.conditional_sum a pu u₀),
    stochasticRecord (Redraw.conditional b pv v₀) (Redraw.conditional_nonneg b hv v₀)
      (Redraw.conditional_sum b pv v₀),?_,?_⟩
  · change _ = Redraw.block (Redraw.weighted f p H)
    rw [show τ = Redraw.block (fun x => p x • H x) from rfl, stochastic_block]
    congr 1
    funext ⟨k,l⟩
    simpa only [F, B, smul_smul] using Redraw.pushforward a b p H k l
  · rw [show τ₀ = Redraw.block (Redraw.weighted f p H) from rfl, stochastic_block]
    have he : (fun x : U × V => ∑ k, ∑ l,
        (Redraw.conditional a pu u₀ x.1 k * Redraw.conditional b pv v₀ x.2 l) •
          Redraw.weighted f p H (k,l)) =
        (fun x => ((pu x.1 / Redraw.mass a pu (a x.1)) *
          (pv x.2 / Redraw.mass b pv (b x.2))) • Redraw.weighted f p H (f x)) :=
      funext (Redraw.restore a b hu hv hr H u₀ v₀)
    rw [he]
    exact Redraw.close_product a b hp hu hv hr hH ht G g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
