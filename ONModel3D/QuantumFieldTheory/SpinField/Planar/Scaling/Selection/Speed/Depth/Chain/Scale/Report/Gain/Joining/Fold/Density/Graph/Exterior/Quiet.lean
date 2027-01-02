module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Away

/-! The lower row of the static exterior inverse is the vacuum functional. Its pairing with the subtracted swing vanishes on the actual measured hull. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network Network.Flow Network.Flow.Joint.Density
open Matrix
open scoped Matrix Classical

section

variable {κ J : Type} [Fintype κ] [DecidableEq κ] [CommRing J]
    {P : Matrix κ κ J} {B : Matrix κ (Fin 1) J} {N : Matrix (Fin 1) κ J}
    {K : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) J} {v : κ → J}

theorem lower_read (hk : K * Block.bordered P B N = 1)
    (hv : v ᵥ* P = v) (hb : (v ᵥ* B) 0 = 1) (z : κ → J) :
    (∑ i, K (.inr 0) (.inl i) * z i) = v ⬝ᵥ z := by
  have h := congrArg (fun x => v ⬝ᵥ x) (Block.equation hk z)
  change v ⬝ᵥ (_ + B *ᵥ (Block.solve K z ∘ Sum.inr)) = v ⬝ᵥ z at h
  rw [dotProduct_add,dotProduct_sub,dotProduct_mulVec v P,hv,sub_self,zero_add,
    dotProduct_mulVec] at h
  rw [← Block.solve_apply]
  simpa only [dotProduct,Fin.sum_univ_one,hb,one_mul,Function.comp_apply] using h

theorem lower_quiet (hk : K * Block.bordered P B N = 1)
    (hv : v ᵥ* P = v) (hb : (v ᵥ* B) 0 = 1)
    {z : κ → J} (hz : v ⬝ᵥ z = 0) (a : J) :
    (fun i => K (.inr 0) (.inl i) * a) ⬝ᵥ z = 0 := by
  calc
    _ = (∑ i, K (.inr 0) (.inl i) * z i) * a := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..
    _ = 0 := by rw [lower_read hk hv hb,hz,zero_mul]

end

open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ
open Network.Flow.Mark (Book)

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J] [FiniteDimensional ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    {D : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {T : Fin r → J}
    {s : F.Solvable τ N r o V} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {d : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Family → Point 2 → J} {w : Family} {g : Sphere}

local notation "Y₀" => word D M π o u x
local notation "C₀" => Network.Flow.Joint.Density.Actual.observed u x D M π o
local notation "K₁" => Block.full D M π u x
  (Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl s.steady (fun _ : Fin 1 => N.vacuum) s.empty)

set_option maxHeartbeats 1800000 in
theorem quiet (a : Network.Flow.Joint.Density.Actual s u x D M π T b L d χ I)
    (e : Room.Enclosure F w g) (y : J) :
    (fun i => K₁ (.inr 0) (.inl i) * y) ⬝ᵥ (C₀ (w,g) - Y₀ w • C₀ (vacant,g)) = 0 := by
  have h₁ : Y₀ vacant = 1 := Network.Flow.Joint.Density.Actual.one
  exact lower_quiet a.empty_inverse a.fixed_vacuum (a.hollow h₁) (a.swing_zero e h₁) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
