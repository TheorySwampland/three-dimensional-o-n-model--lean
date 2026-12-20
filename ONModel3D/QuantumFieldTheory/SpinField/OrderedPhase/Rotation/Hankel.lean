module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
public import NonzeroQFT.SpectralPacketSupport

/-! A stationary reflected pairing gives a space-time Hankel kernel.
Each test carries half the common delay. Negative tangential shifts
give the spatial difference in the order used by the packet kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal SpaceTimeHankelPositive shiftProbe shiftProbe_apply)
open scoped ComplexOrder

theorem smear_hankel {P : Pair} {m : FieldMirror} {v : Point 2}
    (hs : Stationary P) (hp : MirrorPositive P m) (hn : PacketNormal m v)
    (T : EuclideanSpace ℝ (Fin 2) → Point 2) (hsub : ∀ y z, T (y - z) = T y - T z)
    (ht : ∀ y, m.level (T y) = 0) (href : ∀ y, m.reflect (T y) = T y)
    {d : ℝ} (hd : 0 < d) (f : RealTest) (hf : HasCompactSupport (⇑f))
    (he : ∀ x, f (m.reflect x) = f x)
    (hside : ∀ x, f x ≠ 0 → -(d / 2) * m.level v < m.level x) :
    SpaceTimeHankelPositive (fun t y => (smear P f ((d + t) • v + T y) : ℂ)) := by
  intro I _ s hpos y c t ht₀
  let a (j : I) := (d / 2 + t / 2 + s j) • v - T (y j)
  let b (j : I) := -((d / 2 + t / 2 + s j) • v) - T (y j)
  have hc (j) : HasCompactSupport (⇑(shiftProbe (a j) f)) :=
    hf.comp_homeomorph (Homeomorph.subRight (a j))
  have hhalf (j : I) (x : Point 2) (hx : m.level x ≤ 0) : shiftProbe (a j) f x = 0 := by
    rw [shiftProbe_apply]
    by_contra h
    have hl := hside _ h
    dsimp only [a] at hl
    rw [hn.level_sub,hn.level_sub,hn.level_smul,ht] at hl
    have hj := hpos j
    have htime : d / 2 ≤ d / 2 + t / 2 + s j :=
      (le_add_of_nonneg_right (div_nonneg ht₀ zero_le_two)).trans (le_add_of_nonneg_right hj)
    have hv := mul_le_mul htime le_rfl hn.positive.le (by positivity)
    linarith only [hl,hx,hv]
  have hleft (j) : m.reflectTest (shiftProbe (a j) f) = shiftProbe (b j) f := by
    have hb : m.reflect (b j) = a j := by
      dsimp only [a,b]
      rw [map_sub,map_neg,map_smul,hn.reflected,smul_neg,neg_neg,href]
    apply SchwartzMap.ext
    intro x
    rw [FieldMirror.reflectTest_apply,shiftProbe_apply,shiftProbe_apply,← hb,← map_sub,he]
  have hdisp (j k) : a k - b j = (d + (t + s j + s k)) • v + T (y j - y k) := by
    dsimp only [a,b]
    rw [hsub]
    module
  refine (hp I c (fun j => shiftProbe (a j) f) hc hhalf).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [hleft,hs.pair_shift,hdisp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
