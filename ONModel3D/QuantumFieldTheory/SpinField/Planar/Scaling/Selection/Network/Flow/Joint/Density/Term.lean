module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Payment
import Mathlib.Tactic.Ring

/-! The two insertion terms at a paid sphere. The second subtracts
the disconnected reading, with exactly the same column coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Flow.Frame (Place)
open Flow.Room (Terminal tag)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {r : ℕ}
    (S : F.Quantity o (Fin F.ends.count × Fin r)) (hs : S.weight = Weight.one)

def integrand : F.Quantity o (Place r × ℕ) :=
  Symbol.sum (fun q : Fin F.ends.count × Bool => (F.grown q.1 q.2).weigh
    (S.pull (fun p : Place r × ℕ => (q.1,p.1.2.2)) (measurable_const.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))) (Symbol.pull_one hs _ _))
    ((F.placed r).pull Prod.fst measurable_fst)
    (by rintro ⟨w,k⟩; cases k <;> rfl)

theorem paid {P : Type} [MeasurableSpace P] (W : Family → ℝ)
    (E : F.Quantity o P) (c : Weight P) (m : P → ℝ) (hm : Measurable m) (p : P)
    (hp : Weight.Pays E.weight c m F.bound p) :
    (F.scale E c m hm).form W p = m p * E.form W p :=
  congrArg (· * E.form W p) (Weight.trim_eq hp)

variable {a : Family × Sphere}

set_option maxHeartbeats 600000 in
theorem integrand_form (ha : Terminal F F.bound a) (W : Family → ℝ) (j : Fin r) (n : ℕ) :
    (1/2:ℝ)^n * (integrand S hs).form W ((a.1,a.2,j),n) =
      (∑ i, (F.ratio.val^3)^(n+1) * W (join a.1 (F.limb i (tag a,n))) * S.form W (i,j)) -
      W a.1 * ∑ i, (F.ratio.val^3)^(n+1) * W (F.limb i (tag a,n)) * S.form W (i,j) := by
  let b : Place r × ℕ := ((a.1,a.2,j),n)
  change (1/2:ℝ)^n * (∑ q : Fin F.ends.count × Bool,
    (F.grown (o := o) q.1 q.2).form W b * S.form W (q.1,j)) = _
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum (a := W a.1),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : (F.grown (o := o) i true).form W b =
      F.swell n * W (join a.1 (F.limb i (tag a,n))) := by
    rw [Frame.grown]
    exact paid W _ _ _ _ b (ha.add i n)
  have hf : (F.grown (o := o) i false).form W b =
      -F.swell n * (W a.1 * W (F.limb i (tag a,n))) := by
    rw [Frame.grown]
    exact paid W _ _ _ _ b (ha.product i n)
  have he : (1/2:ℝ)^n * F.swell n = (F.ratio.val^3)^(n+1) := by
    rw [Frame.swell,← mul_assoc,← mul_pow,div_mul_cancel₀ _ two_ne_zero,one_pow,one_mul,pow_mul]
  rw [Fintype.sum_bool]
  dsimp only
  rw [ht,hf,← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
