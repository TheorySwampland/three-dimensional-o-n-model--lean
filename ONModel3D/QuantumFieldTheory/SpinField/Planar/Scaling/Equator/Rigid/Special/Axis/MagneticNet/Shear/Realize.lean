module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Implementation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap.Translation

/-! Realize null shears by modular boosts in the centralizer of the trivial implementations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

namespace Shear

open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {S : Motion H}

local notation "B" => fun r => boostAt G.vacuum (G.net.cut 0) r

private theorem action_realize (hs : Implements G T Swap.exchange S) (hs2 : S * S = 1)
    (hb : ∀ r > 0, Implements G T (boost r) (B r)) (s : Step) :
    ∃ V : Motion H, Implements G T (action s) V ∧
      ∀ Z : Motion H, Implements G T id Z → Commute Z V := by
  obtain ⟨flag, r⟩ := s
  cases flag
  · exact ⟨B r.val, hb r.val r.property, fun _ hZ => hZ.trivial r.val⟩
  · refine ⟨S * B r.val * S, (hs.mul (hb r.val r.property)).mul hs, fun Z hZ => ?_⟩
    have hgeom : (Swap.exchange ∘ id) ∘ Swap.exchange = id :=
      funext Swap.exchange_twice
    have hconj : Implements G T id (S * Z * S) := by
      simpa only [hgeom] using (hs.mul hZ).mul hs
    have hleft (V : Motion H) : S * (S * V) = V := by rw [← mul_assoc, hs2, one_mul]
    have hright (V : Motion H) : (V * S) * S = V := by rw [mul_assoc, hs2, mul_one]
    show Z * (S * B r.val * S) = (S * B r.val * S) * Z
    calc
      Z * (S * B r.val * S) = S * ((S * Z * S) * B r.val) * S := by
        simp only [mul_assoc, hleft]
      _ = S * (B r.val * (S * Z * S)) * S :=
        congrArg (fun V : Motion H => S * V * S) (hconj.trivial r.val).eq
      _ = (S * B r.val * S) * Z := by simp only [← mul_assoc, hright]

theorem realize (hs : Implements G T Swap.exchange S) (hs2 : S * S = 1)
    (hb : ∀ r > 0, Implements G T (boost r) (B r)) (b : ℝ) :
    ∃ V : Motion H, Implements G T (weylMove 0 b) V ∧
      ∀ Z : Motion H, Implements G T id Z → Commute Z V := by
  have hword (w : List Step) :
      ∃ V : Motion H, Implements G T (word w) V ∧
        ∀ Z : Motion H, Implements G T id Z → Commute Z V := by
    induction w with
    | nil => exact ⟨1, Implements.one G T, fun Z _ => Commute.one_right Z⟩
    | cons s w ih =>
      obtain ⟨Vs, hs', hcs⟩ := action_realize hs hs2 hb s
      obtain ⟨Vw, hw, hcw⟩ := ih
      exact ⟨Vs * Vw, hs'.mul hw, fun Z hZ => (hcs Z hZ).mul_right (hcw Z hZ)⟩
  obtain ⟨w, hw⟩ := exists_word b
  simpa only [funext hw] using hword w

end Shear

namespace Swap

open Filter MeasureTheory Collision NonGaussian Equator.Loop.Time
open UniqueCFT.Geometry.Pulse (time position)
open Lower.Surface (slice slice_eq)
open Lower.Symmetry.Flip (swap)
open Recovery.Plane.Cone.Physical (translation)

variable {ν : State} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {ht : Tendsto t U atTop}

theorem implements (g : Trace.Grid hν hW ht) :
    Shear.Implements g.surface (translation hν hW ht) exchange (swap.shift hν hW ht) where
  vacuum := swap.shift_vacuum hν hW ht
  translate p x := by
    obtain ⟨s, z, rfl⟩ : ∃ s z, slice s z = p := ⟨time p, position p, slice_eq p⟩
    rw [exchange_slice]
    exact swap_translation hν hW ht s z x
  image := image g
  open_map _ := isOpen_exchange

end Swap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
