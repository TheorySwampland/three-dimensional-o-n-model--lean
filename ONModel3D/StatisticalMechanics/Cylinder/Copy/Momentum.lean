module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Translation
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Character
import Mathlib.Tactic

/-! A wave transforms under one character exactly when it satisfies
the prescribed equations for both generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

variable {N L : ℕ+}

theorem generators (y : Square L) :
    y = (y 0).val • (Pi.single (0 : Fin 2) 1 : Square L) +
      (y 1).val • (Pi.single (1 : Fin 2) 1 : Square L) := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply]
  fin_cases i <;> simp [nsmul_eq_mul]

theorem from_generators (P : Square L → Prop) (hz : P 0)
    (ha : ∀ y z, P y → P z → P (y+z))
    (h : ∀ i, P (Pi.single i 1)) (y : Square L) : P y := by
  have hn (i : Fin 2) (n : ℕ) : P (n • Pi.single i 1) := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [succ_nsmul]; exact ha _ _ ih (h i)
  rw [generators y]
  exact ha _ _ (hn _ _) (hn _ _)

theorem hasMomentum_iff {k : Momentum} {f : Wave N L} :
    HasMomentum (some k) f ↔
      ∀ (y : Square L) (s : Layer N L), f (translate N y s) = phase (reduce L k) y * f s := by
  constructor
  · intro h
    refine from_generators _ ?_ ?_ ?_
    · intro s
      rw [translate_zero,AddChar.map_zero_eq_one,one_mul]
    · intro y z hy hz s
      rw [translate_add,hy,hz,AddChar.map_add_eq_mul,mul_assoc]
    intro i s
    rw [phase_reduce]
    exact h _ rfl i s
  intro h j hj i s
  cases hj
  rw [← phase_reduce]
  exact h _ s

theorem momentum_iff {k : Momentum} {f : Wave N L} :
    HasMomentum (some k) f ↔
      ∀ y : Square L, Vacuum.pullMap (translate N y) f = phase (reduce L k) y • f := by
  rw [hasMomentum_iff]
  exact ⟨fun h y => ContinuousMap.ext (h y),fun h y s => DFunLike.congr_fun (h y) s⟩

theorem momentum_reduce {k j : Momentum} (h : reduce L k = reduce L j) (f : Wave N L) :
    HasMomentum (some k) f ↔ HasMomentum (some j) f := by
  rw [momentum_iff,momentum_iff,h]

theorem momentum_turn (g : GroupO N) {p : Option Momentum} {f : Wave N L}
    (h : HasMomentum p f) : HasMomentum p (Vacuum.pullMap (Vacuum.turn L g) f) :=
  fun k hk i s => h k hk i (Vacuum.turn L g s)

theorem momentum_vacuum {β r : ℝ} {f : Wave N L} (h : IsVacuumValue N L β r)
    (he : IsEigenfunction β r f) : HasMomentum (some 0) f := by
  rw [momentum_iff]
  intro y
  have hz : reduce L 0 = 0 := by ext; simp [reduce]
  rw [translate_fixed y h he,hz,(phase_eq_zero _).mpr rfl,AddChar.zero_apply,one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
