module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Gram

/-! At the unmarked rung the full compensated pairing is exactly the ordinary pairing. The equality uses only the actual value on the two sheets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Critical Filter
open Calibration.High (table)
open Calibration.High.Interpret (Stamp)
open Joint.Change (exterior)
open Eliminate (low)
open Slot (atLevel ladder_entries)
open Experiment.Price (rotate)
open scoped Topology
variable {Q : FieldLaw 2} {Δ p p' d σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p'))
    {G : Frame κ}
open Joint.Change (dual dual_near pairing)
open Slot (Block sampled_entry)
open Calibration.High (weight)
open scoped Ring
local notation "B" => (κ → ℝ)
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {q : G.Tables} {μ θ : Wide} {N : Tuning κ} {k : ℕ}
    {W : Flow.Family → ℝ} (s : F.Solvable ι N k o W)

def unmarked (F : Frame κ) (U : Flow.Family → ℝ) (i j : κ) : ℝ :=
  ∑ z : Fin F.ends.count × Fin F.ends.count,
    F.ends.left i z.1 * F.ends.right j z.2 * U (F.bridge z.1 z.2 0)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem unmarked_transport (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) (he : G.ends = F.ends) (a : ℝ) (U : Flow.Family → ℝ)
    (i j : κ) : unmarked G (Calibration.High.weight a U) i j = unmarked F U i j := by
  cases F
  cases G
  dsimp only at hp hl ha he
  subst_vars
  unfold unmarked
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Calibration.High.weight,Frame.bridge_zero,count_join,Frame.topWord,Frame.lowWord,Pattern.count_at,
    Pattern.count_at,Nat.add_zero,pow_zero,one_mul]
  rfl

theorem ordinary_pairing (hp : F.Paid N F.bound) :
    ∀ᶠ y in 𝓝 (F.slice o θ.width), ∀ i j,
    entry i j (pairing o θ y) = unmarked F
      (Flow.value F.cost F.period_pos (F.put o θ.width y) θ.width) i j := by
  filter_upwards [sampled_entry θ (F.pairing o) rfl] with y hy i j
  rw [pairing,entry_matrix]
  exact (hy (i,j)).trans (Frame.pairing_form hp o _ i j)

theorem dual_eq :
    ∀ᶠ y in 𝓝 (F.slice o θ.width), dual s θ y = (pairing o θ y)⁻¹ʳ := by
  have he : IsUnit (pairing o θ (F.slice o θ.width)) := by
    rw [pairing,F.put_slice,(F.pairing o).sampled_base rfl s.steady]
    exact s.pairing
  filter_upwards [dual_near θ s,
    (Joint.Change.pairing_analytic o θ).continuousAt.eventually (Units.isOpen.mem_nhds he)]
    with y h hy
  change dual s θ y * pairing o θ y = 1 at h
  rw [← one_mul ((pairing o θ y)⁻¹ʳ),← h,mul_assoc,Ring.mul_inverse_cancel _ hy,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
