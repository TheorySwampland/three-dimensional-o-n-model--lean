module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Action
import Mathlib.Tactic

/-! Continuous convergence with a moving spin frame, pole and Fourier phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading

open Filter
open Direction (column north layerMean)
open Restriction (H)
open Mehler (Label)
open Vacuum (orthogonal)
open scoped Topology Matrix

variable {N L : ℕ+} {S : Finset Label}

variable {α : Type*} {l : Filter α} {u : α → GroupO N} {b : GroupO N}

theorem tendsto_orthogonal (hu : Tendsto u l (𝓝 b)) {v : α → SpinSpace N} {w : SpinSpace N}
    (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => orthogonal (u n) (v n)) l (𝓝 (orthogonal b w)) := by
  have hc : Tendsto (fun n => (u n).val *ᵥ (fun i => v n i))
      l (𝓝 (b.val *ᵥ (fun i => w i))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun j _ =>
      (((Degree.continuous_coordinate i j).tendsto _).comp hu).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) j).tendsto _).comp hv)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).tendsto _).comp hc

theorem tendsto_twist (hu : Tendsto u l (𝓝 b)) {a : α → ℂ} {c : ℂ} (ha : Tendsto a l (𝓝 c))
    {p : α → Pair N} {z : Pair N} (hp : Tendsto p l (𝓝 z)) :
    Tendsto (fun n => twist (u n) (a n) (p n)) l (𝓝 (twist b c z)) := by
  have hr := (Complex.continuous_re.tendsto c).comp ha
  have hi := (Complex.continuous_im.tendsto c).comp ha
  have h₁ := tendsto_orthogonal hu hp.fst_nhds
  have h₂ := tendsto_orthogonal hu hp.snd_nhds
  exact ((hr.smul h₁).sub (hi.smul h₂)).prodMk_nhds ((hi.smul h₁).add (hr.smul h₂))

variable {p : α → Full N S} {z : Full N S} {τ : Momentum → ℂ}

theorem tendsto_move (hu : Tendsto u l (𝓝 b)) {d : α → SpinSpace N} {v : SpinSpace N}
    (hd : Tendsto d l (𝓝 v)) {t : α → Momentum → ℂ}
    (ht : ∀ k, Tendsto (fun n => t n k) l (𝓝 (τ k))) (hp : Tendsto p l (𝓝 z)) :
    Tendsto (fun n => move (u n) (d n) (t n) (p n)) l (𝓝 (move b v τ z)) := by
  refine ((continuous_proj N S).tendsto _).comp
    (((tendsto_orthogonal hu hp.fst_nhds).add hd).prodMk_nhds ?_)
  refine tendsto_pi_nhds.mpr fun k => ?_
  have hk := tendsto_pi_nhds.mp hp.snd_nhds k
  exact hk.fst_nhds.prodMk_nhds (tendsto_twist hu (ht k.val.val.val) hk.snd_nhds)

theorem continuous_φ (S : Finset Label) (u : GroupO N) (y : Square L) :
    Continuous (φ (S:=S) u y) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_move tendsto_const_nhds tendsto_const_nhds (fun _ => tendsto_const_nhds) tendsto_id

variable {L : α → ℕ+} {y : ∀ n, Square (L n)} {g : H N} {x : Rotor.Field N}

theorem tendsto_φ (hu : Tendsto u l (𝓝 g.val))
    (hx : Tendsto (fun n => Real.sqrt (L n).val • ((column (u n)).val - (north N).val))
      l (𝓝 (Chart.pack (x, 0))))
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) l (𝓝 (τ k)))
    (hp : Tendsto p l (𝓝 z)) :
    Tendsto (fun n => φ (u n) (y n) (p n)) l (𝓝 (Truncation.forward g x τ (proj z))) := by
  rw [← move_pack]
  exact tendsto_move hu hx hτ hp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading
end
