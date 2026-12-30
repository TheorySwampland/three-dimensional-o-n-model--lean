module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table

/-! Assemble all widths of the magnetic table at a cutoff using
the same real coordinates of finitely many arc tests. The germs
commute with restriction even before passage to the quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open MvPowerSeries Germ Network Filter
open Separated (Coordinate)
open scoped Topology

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {F : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (d : Direction ι (Table.Map Ω)) (hz : ∀ i, constantCoeff (F i) = 0)
    (T : ℕ → Ω → Separated.Quotient F M)

include hz in
theorem reconstruct
    (ho : ∀ k t, Separated.residue hz (T k t) = d.point k t)
    (ht : ∀ k (c : Coordinate F M), ∃ x : Table.Map Ω, ∀ t, x t = c.read (T k t))
    (hr : ∀ k (c : Coordinate F M) (x : Table.Map Ω), (∀ t, x t = c.read (T (k+1) t)) →
      ∀ t, d.relax k x t = c.read (T k t)) :
    ∃ z : Representative d, ∀ k t, z.value F M k (Table.eval t) = T k t := by
  obtain ⟨b,c,g,hg,he⟩ := coordinates F M
  choose x hx using fun k i => ht k (c i)
  let Z (k : ℕ) (v : ι → ℝ) := ∑ i : Fin b, g i v • x k i
  have hZ (k) : AnalyticAt ℝ (Z k) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => (hg i).smul analyticAt_const
  have hs (k : ℕ) (t : Ω) : sample F M (Table.eval t ∘ Z k) = T k t := by
    have hu : Table.eval t ∘ Z k = fun v => ∑ i, g i v * (c i).read (T k t) := by
      funext v
      simp only [Function.comp_apply,Z,map_sum,map_smul,Table.eval_apply,hx,smul_eq_mul]
    rw [hu,he]
  have h₀ (k) : Z k 0 = d.point k := by
    apply Table.ext
    intro t
    exact (sample_zero F M hz (Table.eval t ∘ Z k)).symm.trans
      ((congrArg (Separated.residue hz) (hs k t)).trans (ho k t))
  have hR (k) : d.relax k ∘ Z (k+1) =ᶠ[𝓝 0] Z k := by
    refine Eventually.of_forall fun v => ?_
    simp only [Function.comp_apply,Z,map_sum,map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (g i v • ·) (Table.ext fun t => ?_)
    exact (hr k (c i) (x (k+1) i) (hx (k+1) i) t).trans (hx k i t).symm
  exact ⟨⟨Z,h₀,hZ,hR⟩,hs⟩

theorem reconstruct_scaled (p : Ω → Separated.Quotient F M)
    (w : ℕ → Ω → ℝ) (r : ℕ → Ω → ℝ)
    (ho : ∀ k t, w k t * Separated.residue hz (p t) = d.point k t)
    (ht : ∀ k (c : Coordinate F M), ∃ x : Table.Map Ω, ∀ t, x t = w k t * c.read (p t))
    (hr : ∀ k (x : Table.Map Ω) t, d.relax k x t = r k t * x t)
    (hw : ∀ k t, r k t * w (k+1) t = w k t) :
    ∃ z : Representative d, ∀ k t, z.value F M k (Table.eval t) = w k t • p t := by
  apply reconstruct d hz (fun k t => w k t • p t)
  · simpa only [map_smul,smul_eq_mul] using ho
  · simpa only [map_smul,smul_eq_mul] using ht
  intro k c x hx t
  rw [hr,hx,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end
