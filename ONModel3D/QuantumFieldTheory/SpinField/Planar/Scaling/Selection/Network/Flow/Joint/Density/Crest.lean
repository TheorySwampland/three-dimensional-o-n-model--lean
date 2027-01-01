module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior

/-! Read both crowns and subtract the vacuum contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (ha : Room.Ample F N F.bound) (hf : Fit F)

local notation "R₀" => Separated.Quotient D M
local notation "Z₀" => word D M π o u x

include hx h₀ in
theorem crest_series (σ : Hulled × ℕ → Family) (hσ : Measurable σ) (c : Weight Hulled)
    (p : Hulled) (hp : Funded (F.read o σ hσ) c p) (μ : Dual ℝ J) :
    HasSum (fun n => μ (Z₀ (σ (p,n))))
      (μ (π (read o u x D M (F.tally (F.read o σ hσ) c (F.flat o) rfl) p))) := by
  have hv := tally D M (F.read o σ hσ) c (F.flat o) rfl hx h₀ hp (μ.comp π.toLinearMap)
  refine hv.congr_fun fun n => ?_
  rw [factor_flat]
  exact (congrArg (μ.comp π.toLinearMap)
    (one_mul (read o u x D M (F.read o σ hσ) (p,n)))).symm

variable (w : Family) (q : Sphere) (b : Fin F.ends.count)
include hx h₀ ha

include hf in
theorem crown (μ : Dual ℝ J) :
    HasSum (fun n => μ (Z₀ (join w (F.crown b ((w,q),n)))))
      (μ (π (read o u x D M (F.crest o b true) (w,q)))) := by
  rw [Frame.crest]
  exact crest_series D M π hx h₀ (fun p => join p.1.1 (F.crown b p))
    (measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk (F.measurable_crown b)))
    F.hulled (w,q) (ha.crown_price hf w q b) μ

include hf in
theorem naked (μ : Dual ℝ J) :
    HasSum (fun n => μ (Z₀ (F.crown b ((w,q),n))))
      (μ (π (read o u x D M (F.crest o b false) (w,q)))) := by
  rw [Frame.crest]
  exact crest_series D M π hx h₀ (F.crown b) (F.measurable_crown b) Weight.one (w,q) (ha.vacant_price hf w q b) μ

set_option maxHeartbeats 800000 in
theorem swing :
    π (read o u x D M (F.swing o b) (w,q)) =
      π (read o u x D M (F.crest o b true) (w,q)) -
        Z₀ w * π (read o u x D M (F.crest o b false) (w,q)) := by
  erw [Frame.swing,summed D M π hx h₀,Fintype.sum_bool]
  rw [sub_eq_add_neg]
  refine congrArg₂ (· + ·) rfl ?_
  have hs := Mark.datum_analytic o u hx w
  have ht := analytic o u hx h₀ (F.crest o b false) (w,q)
  rw [constant D M π _ _ (hs.mul ht) (-1)]
  · change (-1:ℝ) • π (sample D M (fun z => Mark.datum o u x w z *
      scalar o u x (F.crest o b false) (w,q) z)) = _
    rw [sample_mul D M hs ht,map_mul,neg_one_smul ℝ]
    rfl
  intro z
  exact paid (chart o u x z) _ _ _ _ _ (ha.drop w q (show |(-1:ℝ)| ≤ 1 by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
