module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Ordinary

/-! Add the centered magnetic response to the ordinary output.
Only the former uses the fast contraction of the chosen gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open Precision.Activity (size)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z : ℝ}
    {η : Wide} {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site) (pad : A) (x : Bundle.Pair F u r)

def row (q : ℝ) :=
  response l y p d z + ordinary g l η z (zone m t) p d U pad (rule hc 0) x q

theorem row_sum :
    ∑ a, row g l y p d z pad x q a = ∑ i, part g η z i q x := by
  simp only [row,Pi.add_apply,sum_add_distrib,response_sum,ordinary_sum,zero_add]

theorem row_bound {D : Finset (Finset Site)} {A₀ L : ℝ}
    (ho : Precision.Fast.On q D d L) (ht : 0 ≤ L)
    (hz : ∀ a, {a} ∉ D → d {a} = 0) (hq : 1 ≤ q) (hx : ‖x‖ ≤ Z)
    (he : ∀ X ∈ D, Bundle.extend F r g.room X (∑ j, d X j) = Bundle.view F u r A₀ X x.1)
    (hy : C = fraction l η * R) :
    size (row g l y p d z pad x q) ≤ R/4*L + fee F η r (zone m t) U n * Z := by
  have hb (a : Site) : size (bare d p {a}) ≤ Z := by
    rw [bare_cost]
    by_cases ha : ({a} : Finset Site) ∈ D
    · rw [← extend_norm g.room,he _ ha,Bundle.view_singleton]
      exact (Bundle.singleton_norm _ _).trans ((norm_fst_le _).trans hx)
    rw [hz a ha]
    simp only [Pi.zero_apply,sum_const_zero,norm_zero]
    exact (norm_nonneg _).trans hx
  refine (add_size _ _).trans (add_le_add ?_
    (ordinary_cost g l η z (zone m t) p d U pad (rule hc 0) x hq hx hb))
  exact (response_bound l y p d z ho ht hz).trans_eq (by rw [hy,fraction_eq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
