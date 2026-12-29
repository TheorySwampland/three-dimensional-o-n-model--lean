module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Weyl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame

/-! The two physical axial boosts give the exact null shear action.
Only the geometric action of the modular boost and reflection on open
regions enters the final kinematics. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear

open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped commutatorElement

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {S : Motion H}

local notation "B" => fun r => boostAt G.vacuum (G.net.cut 0) r

theorem strict (hs : Implements G T Swap.exchange S) (hs2 : S * S = 1)
    (hb : ∀ r > 0, Implements G T (boost r) (B r)) :
    ∃ Q : ℝ → Motion H, (∀ b, Implements G T (weylMove 0 b) (Q b)) ∧
      (∀ b c, Q (b+c) = Q b * Q c) ∧ ∀ r > 0, ∀ b, B r * Q b = Q (r*b) * B r := by
  choose P hp hc using realize hs hs2 hb
  obtain ⟨hadd,hscale⟩ := compare hb hp hc
  refine ⟨fun b => ⁅B 2,P b⁆,corrected hb hp,corrected_add hadd hscale,?_⟩
  intro r hr b
  apply corrected_scale hscale hr _ b
  rw [Commute,SemiconjBy,boostAt_eq G.base,boostAt_eq G.base,
    ← unitary_add,← unitary_add,add_comm]

end

open Filter MeasureTheory Collision NonGaussian Equator.Loop.Time
open Lower.Symmetry.Flip (swap)
open Recovery.Plane.Cone.Physical (translation translation_vacuum)

variable {ν : State} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {ht : Tendsto t U atTop}

theorem actual (g : Trace.Grid hν hW ht)
    (h : (∀ r > 0, ∀ O, IsOpen O →
      conjugate (boostAt g.surface.vacuum (g.surface.net.cut 0) r) (g.surface.net.alg O) =
        g.surface.net.alg (boost r '' O)) ∧
      ∀ O, IsOpen O →
        (mirror g.surface.base).image (g.surface.net.alg O) = g.surface.net.alg (reflect ⁻¹' O)) :
    Nonempty (Kinematics g.surface) := by
  let G := g.surface
  let T := translation hν hW ht
  let B := boostAt G.vacuum (G.net.cut 0)
  have hv : ∀ p, T.op p G.vacuum = G.vacuum := translation_vacuum hν hW ht
  have hb := (Null.translate g.covariant hv (Null.spectrum hν hW ht)).1
  have hi (r : ℝ) (hr : 0 < r) : Implements G T (boost r) (B r) := by
    refine ⟨?_,hb r hr,h.1 r hr,fun _ => Turn.isOpen_boost_image hr⟩
    dsimp only [B]
    rw [boostAt_eq G.base,unitary_vacuum]
  have hs : swap.shift hν hW ht * swap.shift hν hW ht = 1 :=
    LinearIsometryEquiv.ext (swap.shift_twice hν hW ht)
  obtain ⟨Q,hQ,hadd,hscale⟩ := strict (Swap.implements g) hs hi
  exact kinematics T G g.covariant hv hb Q hadd (fun b => (hQ b).vacuum)
    (fun b => (hQ b).translate) (fun b => (hQ b).image) hscale h.1 h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear
