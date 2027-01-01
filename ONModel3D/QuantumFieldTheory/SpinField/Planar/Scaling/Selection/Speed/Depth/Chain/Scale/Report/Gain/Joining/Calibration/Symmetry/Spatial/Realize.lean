module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Average

/-! The unique constant mode stays at a single index. Its
coefficient is the sum of the displaced constant coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit site)
open Letter.Period.Magnetic.Report (Mode Fourier zone)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {Δ C : ℝ}
    {β : Group3 →* Equiv.Perm A} {P : Fourier m A Θ Δ C}

open Letter.Packet.Field.Symmetry (Compatible)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic
variable {r : ℝ} {K : Reference.Channel (width m) A} {mark : Fin 2 → A → ℝ}

def Plain (β : Group3 →* Equiv.Perm A) (mark : Fin 2 → A → ℝ) :=
  ∀ g : Space, ∀ j a, mark j (β (motion g) a) = mark j a

omit [Fintype A] in
theorem read (hm : Plain β mark) (g : Space) (j : Mode A) (a : A) :
    Report.read mark (β (motion g) a) (mode β g j) = Report.read mark a j := by
  cases j with
  | inl i => exact hm g i a
  | inr b =>
    change (if β (motion g) b = β (motion g) a then (1:ℝ) else 0) = _
    rw [Equiv.apply_eq_iff_eq]
    rfl

def input (β : Group3 →* Equiv.Perm A) (g : Space) (y : Site → A) :=
  Meet.Restart.Layer.relabel (site ((motion g)⁻¹).1) (β ((motion g)⁻¹)) y

omit [Fintype A] in
theorem digit_input (g : Space) (y : Site → A) (i : Grid m) :
    input β g y (digit g m i).val = β (motion g) (y i.val) := by
  change (β ((motion g)⁻¹)).symm (y (site g⁻¹ (site g i.val))) = _
  rw [map_inv,map_inv]
  change β (motion g) (y ((site g).symm (site g i.val))) = _
  rw [Equiv.symm_apply_apply]

theorem shifted (hk : Compatible β K) (g : Space) (a : A) (y : Site → A) :
    (K.rule (fun j => input β g y j.val)).mass (β (motion g) a) =
      (K.rule (fun j => y j.val)).mass a := by
  have he := hk ((motion g)⁻¹) y 0 a
  have hs : site g⁻¹ 0 = 0 := by
    apply add_left_cancel (a := site g⁻¹ 0)
    rw [← _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.site_add,zero_add,add_zero]
  have h₀ (w : Site → A) : K.input w 0 = fun j => w j.val := by
    funext i
    rw [Reference.Channel.input,smul_zero,zero_add]
  change (K.rule (K.input (input β g y) 0)).mass ((β ((motion g)⁻¹)).symm a) =
    (K.rule (K.input y (site g⁻¹ 0))).mass a at he
  rw [hs,h₀,h₀,map_inv] at he
  exact he

theorem realize (hp : P.Realizes K mark r) (hk : Compatible β K) (hm : Plain β mark) :
    (average β P).Realizes K mark r := by
  intro y a
  let f (z : Grid m → Mode A → ℂ) := ∏ i ∈ zone m r,
    (1 + ∑ j, z i j * Complex.ofReal (Report.read mark (y i.val) j))
  have he (g : Space) : ∑ θ, P.amp (β (motion g) a) θ * f (z β P (g,θ)) =
      Complex.ofReal ((K.rule (fun j => y j.val)).mass a) := by
    rw [← shifted hk g a y,hp]
    refine sum_congr rfl fun θ _ => congrArg (_ * ·) ?_
    refine prod_bij (fun i _ => digit g m i) (fun i hi => (Cube.zone_digit (motion g) m r i).mp hi)
      (fun _ _ _ _ h => (digit g m).injective h) ?_ ?_
    · intro b hb
      obtain ⟨i,rfl⟩ := (digit g m).surjective b
      exact ⟨i,(Cube.zone_digit (motion g) m r i).mpr hb,rfl⟩
    intro i _
    refine congrArg (1 + ·) (Fintype.sum_equiv (mode β g) _ _ fun j => ?_)
    rw [digit_input,read hm]
    rfl
  rw [expand β P a f]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  rw [show (size:ℂ) * Fintype.card Space = 1 by exact_mod_cast unit,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
