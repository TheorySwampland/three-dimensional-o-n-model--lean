module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Entry

/-! Convert the intrinsic height charge to an exact mark charge on the frame used by the insertion kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Calibration.High

variable {ι : Type} [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {d : ℕ} {W : Transfer.Values} (g : Grade.Gain F o)
    (Z : F.Solvable ι T d o W) (hf : Fit F) (i : Fin F.ends.count) (j : Fin d)
    {ξ : ℝ → Table.Map F.Tone}

open Start.Contact (raw)

variable {G : Frame κ}

omit [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem padded_change (h : G.ratio = F.ratio) (p : Root) : padded G p = padded F p := by
  simp only [padded,half,Motor.half,Motor.seam,sphere,h]

theorem high_read (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice g.sheet a₀.width)
    (h₁ : G.ratio = F.ratio) (h₂ : G.cost = g.a * F.cost) (h₃ : G.protect = F.protect) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Root, Legal G.protect G.ratio.val p.2.2.2 →
      IsMark p.2.2 p.2.1 → ∀ b : Pair G,
      Transfer.price G true a₀ (padded G p) * high g Z i j hf a₀ ξ t p =
        Transfer.amount g.a (inner G b p) *
          (Z.motor.side true i).form (raw F o a₀ (g.down ∘ ξ) t) (half F true p,j) := by
  filter_upwards [price_identity g Z hf i j hξ h₀] with t ht p hw hm b
  rw [h₁,h₃] at hw
  have he := ht p hw hm
  rw [← amount_cap b,padded_change h₁]
  apply mul_left_cancel₀ (Transfer.price_pos F true a₀ (padded F p)).ne'
  rw [mul_left_comm _ (Transfer.price G ..),he]
  rw [← mul_assoc,← mul_assoc,price_factor h₁ h₂ g.one]
  ring

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
