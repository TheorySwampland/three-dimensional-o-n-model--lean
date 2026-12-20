module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Displaced
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ComplexTime

/-! Each of the two diagonal reflected spaces gives a bounded
continuation in one variable with the other displacement real.
The trace on the common real quadrant is the original moment family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal clusterTensor)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {m : FieldMirror} {n τ c : Point 2}
  {k l : ℕ} {f : Test 2 k} {g : Test 2 l} {i j : Fin 3}

def Gap.extension (hn : PacketNormal m n) (hτ : m.level τ = 0)
    (h : Gap m c f g) (hr : Reflected M m) (a : Fin k → Fin N) (b : Fin l → Fin N) :
    Slice rightPlane (fun u v =>
      M (k+l) (Fin.append a b) (clusterTensor f g (c+c+(u • n + v • τ)))) := by
  let x := hr.gram.vector (h.first hn a)
  let y := hr.gram.vector (h.second hn b)
  let T (v : ℝ) := hr.translate (tangent hn hτ v) y
  refine ⟨fun z v => ⟪x, hr.complexTime (normal hn) z (T v)⟫_ℂ,
    ‖x‖ * (2*‖y‖),by positivity,?_,?_,?_,?_⟩
  · have ht : Continuous T := (hr.continuous_translate y).comp (continuous_tangent hn hτ)
    have hc : ContinuousOn (fun t : ℂ × ℝ => hr.complexTime (normal hn) t.1)
        (rightPlane ×ˢ univ) :=
      (hr.continuous_complexTime _).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact continuousOn_const.inner (hc.clm_apply (ht.comp continuous_snd).continuousOn)
  · exact fun v => hr.differentiable_complexTime_inner _ x (T v)
  · intro z hz v
    apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
    apply ((hr.complexTime _ z).le_of_opNorm_le (hr.complexTime_norm_le _ z hz) _).trans
    exact mul_le_mul_of_nonneg_left (hr.translate_contraction (tangent hn hτ v) y) (by norm_num)
  · intro u hu v
    change 0 < u at hu
    rw [hr.complexTime_real _ _ hu]
    exact h.matrix_time hn hτ hr a b u v hu.le

theorem JointMirrors.cross (hr : JointMirrors M) (hij : i ≠ j)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (a : Fin k → Fin N) (b : Fin l → Fin N) :
    ∀ᶠ r : ℝ in atTop, Cross rightPlane (fun u v =>
      M (k+l) (Fin.append a b) (clusterTensor f g (shift i j (2*r) u v))) := by
  filter_upwards [gap_diagonals hij hf hg] with r h
  constructor
  · simp only [shift_plus]
    exact ⟨h.1.extension (plus_forward hij) (minus_tangent hij)
      (hr.negativeDiagonal i j hij) a b⟩
  · simp only [shift_minus]
    exact ⟨h.2.extension (minus_forward hij) (plus_tangent hij) (hr.diagonal i j hij) a b⟩

/-- A common delay and both bounded continuations for a finite sum of
products. The labels may vary with the summand and the degree. -/
theorem JointMirrors.cross_sum (hr : JointMirrors M) (hij : i ≠ j)
    {ι : Type*} [Fintype ι] {s t : ι → ℕ}
    (a : (p : ι) → Fin (s p) → Fin N) (b : (p : ι) → Fin (t p) → Fin N)
    (F : (p : ι) → Test 2 (s p)) (G : (p : ι) → Test 2 (t p))
    (hF : ∀ p, HasCompactSupport ⇑(F p)) (hG : ∀ p, HasCompactSupport ⇑(G p))
    (w : ι → ℂ) :
    ∀ᶠ r : ℝ in atTop, Cross rightPlane (fun u v => ∑ p,
      w p * M (s p+t p) (Fin.append (a p) (b p))
        (clusterTensor (F p) (G p) (shift i j (2*r) u v))) := by
  filter_upwards [eventually_all.mpr fun p => hr.cross hij (hF p) (hG p) (a p) (b p)]
    with r h
  exact Cross.sum Finset.univ fun p => (h p).mul (w p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
