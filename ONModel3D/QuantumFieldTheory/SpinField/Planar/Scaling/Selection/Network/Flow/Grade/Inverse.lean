module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Physical

/-! Inverting the finite Gram matrix gives analytic entries whose stationary classes agree with the formal inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter Mark
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Germ (formal formal_mul formal_sum)
open scoped Topology Ring Classical

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {F : Frame κ}

variable {L : Mark.Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] (MvPowerSeries ι ℝ)} {U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ}
variable {D : Module.End (MvPowerSeries ι ℝ) (κ → (MvPowerSeries ι ℝ))}

def dualAt (F : Frame κ) (U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ) (z : (ι → ℝ)) :
    Module.End ℝ (κ → ℝ) := ((matrixAt F U z)⁻¹ʳ).toLinearMap

variable (h : Physical Z L U)

include h

theorem Physical.dual (hu : IsUnit (matrixAt F U 0)) :
    (∀ᶠ z in 𝓝 0, ∀ y, gram F (U z) (dualAt F U z y) = y) ∧
    ∀ i j, AnalyticAt ℝ (fun z => Book.entry (dualAt F U z) i j) 0 := by
  constructor
  · filter_upwards [(h.analytic_gram F).continuousAt.eventually (Units.isOpen.mem_nhds hu)] with z hz y
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hz) y
  obtain ⟨d,hd⟩ := hu
  have hi : AnalyticAt ℝ Ring.inverse (matrixAt F U 0) := hd ▸ analyticAt_inverse d
  intro i j
  exact ((Flow.entry i j).analyticAt _).comp (hi.comp (h.analytic_gram F))

theorem Physical.real_dual (hu : IsUnit (matrixAt F U 0))
    (hd : ∀ y, gram F L (D y) = y) (i j : κ) :
    Realizes Z (Book.entry D i j) (fun z => Book.entry (dualAt F U z) i j) := by
  obtain ⟨hE,hA⟩ := h.dual hu
  let W := Realizes.quotient Z
  let A := W.mapMatrix (Matrix.of (Book.entry (gram F L)))
  let B := Matrix.of (fun i j => W (formal (fun z => Book.entry (dualAt F U z) i j)))
  have ha := congrArg W.mapMatrix (Book.entry_mul _ _ hd)
  rw [map_mul,map_one] at ha
  have hb : A * B = 1 := by
    ext i j
    have hg := fun k => (h.entry F i k).1
    let f (k : κ) z := Book.entry (gram F (U z)) i k * Book.entry (dualAt F U z) k j
    have he : (fun z => ∑ k, f k z) =ᶠ[𝓝 0] fun _ => (1 : Matrix κ κ ℝ) i j := by
      filter_upwards [hE] with z hz
      exact congrArg (fun M : Matrix κ κ ℝ => M i j) (Book.entry_mul _ _ hz)
    have he' := Germ.congr he
    rw [formal_sum (u := f) (fun k => (hg k).mul (hA k j))] at he'

    have hq := (Realizes.constant Z ((1 : Matrix κ κ ℝ) i j)).eq
    rw [← he',map_sum] at hq
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (Eq.trans hq.symm ?_)
    · exact Finset.sum_congr rfl fun k _ => by
        change W (Book.entry (gram F L) i k) *
          W (formal (fun z => Book.entry (dualAt F U z) k j)) = W (formal (f k))
        unfold f
        rw [formal_mul (hg k) (hA k j),map_mul,(h.entry F i k).eq]
    rw [Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  refine Realizes.make (hA i j) ?_
  have ht : W.mapMatrix (Matrix.of (Book.entry D)) = B :=
    left_inv_eq_right_inv (mul_eq_one_comm.mp ha) hb
  exact congrArg (fun M => M i j) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
