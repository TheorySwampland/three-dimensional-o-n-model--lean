module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Real.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Real.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Decay

/-! The zero-order comparison uses the actual reduced step and the
same root gradient as the formal packet transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical NonGaussian
open Period (packetGradient)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Setup v r)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem real_comparison
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) :
    let P := v.U.reduced v.homogeneous v.estimates
    let δ := packetGradient (v := v) 0
    (∀ z, δ z = 0 → δ (P z) = 0) →
    ∀ (y : v.U.Sym v.fixed) (u : Fin r → ℝ),
      (∀ i, (s.reading i).column y = 0) →
      δ (P y-y) = δ (∑ i, u i • s.dynamics.basis i) →
      δ y = 0 ∧ u = 0 := by
  dsimp only
  intro hker y u hj hy
  let P := v.U.reduced v.homogeneous v.estimates
  let δ := packetGradient (v := v) 0
  let z : v.U.Sym v.fixed := ∑ i, u i • s.dynamics.basis i
  have hz : P z = z := by
    simp only [P,z,map_sum,map_smul,s.dynamics.split.fixed]
  have hδsub (x y : v.U.Sym v.fixed) := δ.map_sub x y
  have hvan (n : ℕ) : δ ((P^n) (P y-y-z)) = 0 := by
    induction n with
    | zero => rw [pow_zero,one_apply_eq_self,hδsub,hy,sub_self]
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact hker _ ih
  have hfixed (n : ℕ) : (P^n) z = z := by
    induction n with
    | zero => rw [pow_zero,one_apply_eq_self]
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,hz]
  have hstep (n : ℕ) : δ ((P^(n+1)) y) - δ ((P^n) y) = δ z := by
    have hn := hvan n
    let Dn := δ.comp (P^n)
    have hDsub (x y : v.U.Sym v.fixed) : Dn (x-y) = Dn x - Dn y := Dn.map_sub x y
    change Dn (P y-y-z) = 0 at hn
    rw [hDsub,hDsub,sub_eq_zero] at hn
    change δ ((P^n) (P y)) - δ ((P^n) y) = δ ((P^n) z) at hn
    rw [hfixed] at hn
    simpa only [pow_succ,mul_apply_eq_comp] using hn
  have ha (n : ℕ) : δ ((P^n) y) = δ y + (n:ℝ) • δ z := by
    induction n with
    | zero => simp only [pow_zero,one_apply_eq_self,Nat.cast_zero,zero_smul,add_zero]
    | succ n ih =>
      rw [sub_eq_iff_eq_add.mp (hstep n),ih,Nat.cast_succ,add_smul,one_smul,add_comm (δ z),add_assoc]
  obtain ⟨hzero,hdrift⟩ :=
    Return.Mark.affine_gradient_zero s hν hS hp hQ he (y := y) hj (b := δ z) ha
  exact ⟨hzero,s.direction_eq_zero_of_root_gradient u hν hS hp hQ he hdrift⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
