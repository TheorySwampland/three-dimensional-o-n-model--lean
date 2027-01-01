module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula

/-! Read a compensated rung before summing the radial series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ ι J : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {u : Wide}
    {x : (ι → ℝ) → Table.Map F.Tone}
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (π : Separated.Quotient D M →ₐ[ℝ] J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

def bridgeMatrix (F : Frame κ) (Z : Family → J) (n : ℕ) : Matrix κ κ J :=
  Matrix.of fun i j => ∑ b : Fin F.ends.count × Fin F.ends.count,
    (F.ends.left i b.1 * F.ends.right j b.2) • Z (F.bridge b.1 b.2 n)

include hx in
theorem ladder_read (hp : F.Paid N F.bound) (n : ℕ) (i j : κ) :
    π (read o u x D M (F.ladders o) (n,i,j)) =
      F.rung n • bridgeMatrix F (fun w => π (sample D M (Mark.datum o u x w))) n i j := by
  let c := fun b : Fin F.ends.count × Fin F.ends.count =>
    F.ends.left i b.1 * F.ends.right j b.2
  let w := fun b : Fin F.ends.count × Fin F.ends.count => F.bridge b.1 b.2 n
  let g := fun z => ∑ b, c b * Mark.datum o u x (w b) z
  have hg : AnalyticAt ℝ g 0 :=
    Finset.analyticAt_fun_sum _ (fun b _ => analyticAt_const.mul (Mark.datum_analytic o u hx (w b)))
  have he : scalar o u x (F.ladders o) (n,i,j) = fun z => F.rung n * g z :=
    funext fun z => Frame.ladders_form hp o (chart o u x z) n i j
  have hw : sample D M g =
      ∑ b, algebraMap ℝ (Separated.Quotient D M) (c b) * sample D M (Mark.datum o u x (w b)) :=
    Mark.Trace.weighted_diagram o u (Mark.Trace.jet D M) hx c w
  rw [read,he,sample_mul D M analyticAt_const hg,sample_const,hw]
  simp only [map_mul,map_smul,map_one,map_sum,AlgHom.commutes,smul_mul_assoc,one_mul]
  simp only [bridgeMatrix,Matrix.of_apply,c,w,Algebra.smul_def]

def matrixRead (u : Wide) (x : (ι → ℝ) → Table.Map F.Tone) (S : F.Quantity o (κ × κ)) :
    Matrix κ κ J := Matrix.of fun i j => π (read o u x D M S (i,j))

include hx h₀ in
theorem rung_read (hp : F.Paid N F.bound) (S : F.Quantity o (κ × κ)) (hs : S.weight = Weight.one)
    (n : ℕ) (i j : κ) :
    π (read o u x D M (F.rungs S hs) (n,i,j)) =
      F.rung (n+1) • (bridgeMatrix F (fun w => π (sample D M (Mark.datum o u x w))) (n+1) *
        matrixRead D M π u x S) i j := by
  have ha k := analytic o u hx h₀ (F.ladders o) (n+1,i,k)
  have hb k := analytic o u hx h₀ S (k,j)
  have h : read o u x D M (F.rungs S hs) (n,i,j) =
      ∑ k, read o u x D M (F.ladders o) (n+1,i,k) * read o u x D M S (k,j) :=
    (sample_sum D M fun k => (ha k).mul (hb k)).trans
      (Finset.sum_congr rfl fun k _ => sample_mul D M (ha k) (hb k))
  rw [h,map_sum,Matrix.mul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_mul,ladder_read D M π hx hp,smul_mul_assoc]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
