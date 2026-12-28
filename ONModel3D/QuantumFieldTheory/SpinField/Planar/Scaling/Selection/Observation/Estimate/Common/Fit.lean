module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Epoch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Half

/-! A charged shell table works for both flows as soon as their
flat radii, radial bounds, and magnetic units fit the same table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical Cover
open Speed (spacing)

variable {ν : Law} {n J m : ℕ} {A D η s t t₀ C : ℝ} {U : Raw} {b : Template}
    {v : Flow n} {l : Fin n → Fin 2} {G : (Fin n → Site) → ℝ} {X : Finset (Fin n → Site)}

def Fits (ν : Law) (a : Spacing) (m M J : ℕ) (D C : ℝ) (v : Flow n)
    (l : Fin n → Fin 2) (x : Fin n → Site) (G : (Fin n → Site) → ℝ) : Prop :=
  ∃ (H : ℕ) (K N : ℝ), Layout m H M x ∧ a.val * H ≤ 1 ∧ Plateau a H x (v x) ∧
    (∀ y, y ∉ box (M-2) → ∀ j, v x j y = 0) ∧
    1 ≤ K ∧ (∀ i, a.val * ‖x i‖ ≤ K/4) ∧ 1 ≤ N ∧
    (∀ d, ∀ z ∈ offsets a m M d, ∀ i j,
      |radial a (v x) j (x i + z)| ≤ N * radius a d) ∧
    allowance ν a J H D K N l x ≤ C * G x

theorem Charged.control (hc : Charged ν U t s m J A D η b) (hA : 0 ≤ A) (hs : 0 < s)
    (hn : 0 < n) (hM : 0 < horizon (spacing t) s)
    (ht : ∀ k ∈ levels (spacing t) m (horizon (spacing t) s), t₀ ≤ instant t (unpack k).1)
    (hf : ∀ x ∈ X, Fits ν (spacing t) m (horizon (spacing t) s) J D C v l x G) :
    Control (partition (spacing t) m (horizon (spacing t) s) b)
      (window (spacing t) m (horizon (spacing t) s) hM hn v) ν U l X G t₀ t
        (η/2) interval (1 + |Real.log (1/1000)|) (A*C) (s^η) := by
  intro x hx j k hk z hz
  obtain ⟨H,K,N,p,ha,hv,h₀,hK,hu,hN,hr,hg⟩ := hf x hx
  have hm := p.mask_bound (i := j) (k := k) (z := z) hn hv h₀ hN (hr _ _ hz j)
  have hb := hc (l := l) hn j hk hz p ha hv hK hu hN hm
  refine ⟨instant t (unpack k).1,ht k hk,shell_shift hk,hb.trans ?_⟩
  rw [mul_assoc A C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hA)
    (mul_nonneg (add_nonneg (price_nonneg _ _) (by positivity)) (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
