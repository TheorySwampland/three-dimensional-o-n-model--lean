module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Settle
import Mathlib.Tactic.Positivity

/-! The actual moving-shell magnetic plan pays its height integral
with a prescribed inverse power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy NonGaussian
open Equator.Window.Ramp Equator.Window.Ramp.Shell
open Budget.Trial
open Budget.Plan (Reserve Grid)
open Budget.Plan.Scale (step sigma epsilon)
open Budget.Trial.Magnetic (old)
open Budget.Plan.Pulse (payment allowance domination)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open scoped ENNReal

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m α C K κ : ℝ}
    {a : Reserve α J} {i : Fin n} {u : Fin n → ℝ}
    {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw g hδ i ν a C p q s)

def plan (k : ℕ) (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B) (hM : 0 < M)
    (hu : u ∈ cube (Fin n)) :
    w.t.MagneticPrice w.U w.W (fun A => ∫ t in Set.Icc (0:ℝ) 1,
      cmi (Magnetic.H g.μ (boxSum ν B)) (old (truth g.P))
        (old (g.seen (i.val+1) (Function.update u i t))) (Magnetic.fresh A))
      (allowance w.t.C (clipOrder w.t.σ k) / ratio g.R w.j ^ k)
      (24*M*C^2 * g.info (boxSum ν B) i.val u) := by
  have he : payment g.μ (boxSum ν B) g.J g.P (g.record i u) = fun A => ∫ t in Set.Icc (0:ℝ) 1,
      cmi (Magnetic.H g.μ (boxSum ν B)) (old (truth g.P))
        (old (g.seen (i.val+1) (Function.update u i t))) (Magnetic.fresh A) := by
    funext A
    simp only [payment,g.record_eq]
  rw [← he]
  have hi := g.info_nonneg (boxSum ν B) hb hδ i u
  refine height w.t k w.U (g.resamples hb) (boxSum ν B) g.P_local g.jin (g.record i u)
    ?_ w.room (domination hν g.σ (w.room.trans g.contains)) (by positivity) ?_ ?_
    (fun _ ha => (w.control hν hb hM hu ha).1) (fun _ ha => (w.control hν hb hM hu ha).2)
  · intro t _ d hd
    exact g.seen_local _ _ (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hd))
  · exact fun ω b _ hi => w.t.covers_all (g.coreGap hδ i) w.width hi ω b
  · intro L hL
    simp only [g.record_eq]
    exact Budget.Plan.Measurable.integrable_cmi g (boxSum ν B) hb hδ i hu (w.inside hL)

theorem average_trial (k : ℕ) (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B)
    (hM : 0 < M) (hm : 1 ≤ m) (hu : u ∈ cube (Fin n)) (hn : 343 ≤ ratio g.R w.j)
    (h₁ : allowance C (clipOrder (sigma α (step J)) (k+2)) ≤ K) (h₂ : 24*M*C^2 ≤ K)
    (hk : 8*κ ≤ epsilon α) (h₃ : 343*K ≤ (ratio g.R w.j)^((1:ℝ)/2))
    (h₄ : 4 * K * Grid.magneticConstant α C J ≤ (ratio g.R w.j)^(epsilon α/4)) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, w.trial u t) ≤
      ENNReal.ofReal ((m^κ)⁻¹/2) * g.amount (boxSum ν B) i.val u + ENNReal.ofReal (1/m^k) := by
  have hK := le_trans (by positivity : 0 ≤ 24*M*C^2) h₂
  have hi := g.info_nonneg (boxSum ν B) hb hδ i u
  have hU : w.U ⊆ move g.y (box (2*g.R)) := Budget.Geometry.core_cover ..
  have he : allowance w.t.C (clipOrder w.t.σ (k+2)) / ratio g.R w.j ^ (k+2) ≤ K / ratio g.R w.j ^ (k+2) := by
    rw [Grid.σ,w.alignment.growth,w.alignment.constant,w.alignment.steps]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  have hκ : 8*κ ≤ epsilon w.t.α := by rwa [w.alignment.growth]
  have hr : 4 * K * Grid.magneticConstant w.t.α w.t.C w.t.J ≤
      (ratio g.R w.j)^(epsilon w.t.α/4) := by
    rwa [w.alignment.growth,w.alignment.constant,w.alignment.steps]
  exact shell_panel (plan w (k+2) hν hb hM hu) k
    (D := fun t => g.seen (i.val+1) (Function.update u i t)) hU hn hm w.selected_ratio hi hK he
    (mul_le_mul_of_nonneg_right h₂ hi) le_rfl hκ h₃ hr (g.resamples hb) g.P_local
    (fun _ _ => g.seen_local _ _) w.room
    (fun _ h => Budget.Plan.Measurable.integrable_cmi g (boxSum ν B) hb hδ i hu (w.inside h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic
end
