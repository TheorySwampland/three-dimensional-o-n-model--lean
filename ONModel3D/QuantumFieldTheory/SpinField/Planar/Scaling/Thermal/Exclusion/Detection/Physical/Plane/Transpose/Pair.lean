module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Transpose.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Strong

/-! Read the moved pair by taking the inner product on the
physical plane. The same formula applies to distinct labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure)
open Delete.Exterior (Motion PointField planeSignal radius_limit)
open Axial (far conjugate)
open Primary (point)
open scoped Topology InnerProductSpace

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {δ : ℝ} {L : Filter (ℕ × ι)}
    {A : Frame P l} {d e : ℝ} {K J : Family N Axial.width}

open Delete.Exterior (cut center)
open Thermal.Dose.Transport.Physical.Sample (Strong)
open Detection.Mixing (pull wave_smul borel_wave)

theorem centered_pair (K J : Family N Axial.width) (d e : ℝ) (z : ℕ × ι)
    (p : ι → ℕ) (c : ℤ)
    (hh : 1 ≤ size (Axial.width z.1) (N z.2))
    (hr : radius (Axial.width z.1) (N z.2) ≤ p z.2) :
    (∫ σ, point d K z.1 z.2 (shift (Pi.single 2 (c-p z.2)) σ) *
      point e (conjugate J) z.1 z.2 (shift (Pi.single 2 (c+p z.2)) σ) ∂vacuum) =
      ⟪planeSignal d K p z,planeSignal e J p z⟫_ℝ := by
  let X := point d K z.1 z.2
  have hp : 1 ≤ p z.2 := by unfold radius at hr; omega
  have hx : DependsOn X (box (p z.2) : Set Site) :=
    Cross.inside (K := K) (d := d) hh hr (fun _ => rfl)
  have hu := cut (p := p z.2) (.of_continuous X.continuous) hx le_rfl hp hh (J z.1 z.2)
  have he : wave (p z.2) X = Axial.width z.1 ^ (-d) • wave (p z.2) (sample K z.1 z.2) :=
    wave_smul _ _ _
  rw [borel_wave,he] at hu
  change _ = ⟪Axial.width z.1 ^ (-d) • wave (p z.2) (sample K z.1 z.2),
    Axial.width z.1 ^ (-e) • wave (p z.2) (sample J z.1 z.2)⟫_ℝ
  rw [real_inner_smul_right]
  change _ = _ * ⟪_,wave (p z.2) (read _ (J z.1 z.2))⟫_ℝ
  rw [← hu,← integral_const_mul,← shift_integral (c-p z.2)
    (fun σ => Axial.width z.1 ^ (-e) * (X σ *
      read _ (transpose (J z.1 z.2)) (shift (center (p z.2 + p z.2)) σ)))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [center]
  rw [stack,show c - (p z.2:ℤ) + ((↑(p z.2+p z.2)):ℤ) = c + p z.2 by omega,mul_left_comm]
  rfl

variable [CompleteSpace P.E] {G : Motion P}
    {D : Label Γ → Requirement P l N} {T : H.Family (Ratio.frame A G) D}

/-- The normalized nonzero one-point waves. -/
def Fields (T : H.Family (Ratio.frame A G) D) : Prop :=
  ∀ a, PointField A (G.orbit (P.bottom (H.charge a)) (P.ground (H.charge a)))
    (P.bottom (H.charge a)) (T a).K

theorem fields [l.NeBot] (T : H.Family (Ratio.frame A G) D)
    {r : ℕ} {B : ℝ} (hs : Delete.Exterior.System A G N r B)
    (hn : Tendsto N l atTop) (hh : Detection.Mixing.RegularHeat P)
    (hu : ∀ a, terminal (H.charge a) (G.terminal 1) = P.ground (H.charge a))
    (hc : ∀ a, G.Charge (H.charge a) (H.adjoint a))
    (he : ∀ a, H.adjoint a = H.charge (Block.opposite a)) : Fields T :=
  Primary.point_field T hs hn hh hu hc he

def vector (G : Motion P) (H : Sector P Γ) (a : Label Γ) (δ : ℝ) :=
  G.orbit (P.bottom (H.charge a)) (P.ground (H.charge a)) δ

theorem translated_pair (hr : Ready T k m) (hn : Tendsto N l atTop) (hδ : 0 < δ)
    (hm : 2*δ < far m) (hl : L ≤ atTop.curry l) (hf : Fields T) (t : ℝ) (a b : Label Γ) :
    Tendsto (fun z => ∫ σ, (transported T k m t δ z a.val).X σ *
      (transported T k m t δ z b.val).Y σ ∂vacuum) L
      (𝓝 (far m ^ (2 * P.bottom (H.charge a)) * ⟪vector G H b δ,vector G H a δ⟫_ℝ)) := by
  let p := fun i => ⌊δ * N i⌋₊
  have hj : Tendsto Prod.snd L l := tendsto_snd.mono_left (hl.trans curry_le_prod)
  have hs (f : Label Γ) : Strong (pull A hj)
      (planeSignal (P.bottom (H.charge f)) (T f).K p) (vector G H f δ) :=
    (hf f _ hδ p (radius_limit hn hδ)).mono_left hl
  refine (((hs b).pair (hs a)).const_mul _).congr' ?_
  filter_upwards [translated hr hn hδ hm hl t a,translated hr hn hδ hm hl t b,
    (Cross.geometry hn hδ hm).filter_mono hl] with z ha hb hz
  dsimp only at ha hb ⊢
  rw [← centered_pair _ _ _ _ _ _ (height t (N z.2)) hz.1 (by
    have := hz.2.1
    unfold p
    omega),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [p]
  rw [ha.1,hb.2,mul_assoc,mul_comm (point _ (conjugate _) _ _ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
