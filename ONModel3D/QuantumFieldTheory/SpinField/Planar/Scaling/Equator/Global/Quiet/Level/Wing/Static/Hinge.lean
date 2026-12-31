module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Static.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For the vacuum, the transverse measurements are available
at all scales. Start the terminal comparison with a zero-length
opening and pay the whole transition with those measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Static

open Real Set Metric Filter
open Loop.Time
open Strong Strong.Chord Strong.Taper
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {τ : ℕ → ℝ} {V : Filter Light.Index} {C : ℝ}

local notation "𝓜" => planeNet G.net

def charge (C : ℝ) := 4*10^20*C

theorem terminal [TopologicalSpace.SeparableSpace H] (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (g : Vacuum G.vacuum)
    (hc : 0 ≤ C) (h : Free G C) : Chord.Terminal G.vacuum 𝓜 (charge C) := by
  intro p hp s hs t ht
  have ha : (0:ℝ) ∈ Ico 0 p := ⟨le_rfl,hp.1⟩
  have hb : p-0 ≤ 2000000*1 := by linarith only [hp.2]
  refine (Taper.finish m hr g hp).trans ((both_sides m hr g hc
    (h 1000000 1) hp ha hb hs ht.1.le).trans ?_)
  simp only [score,shown_zero,left,Hinge.given,chargeAt_self,zero_add]
  exact ENNReal.ofReal_le_ofReal (by unfold charge; linarith only)

theorem rotations (hr : Corner.Rotations G ξ) : Corner.Rotations G (fun _ => G.vacuum) := by
  intro a b h
  obtain ⟨U,hU,_,he⟩ := hr a b h
  exact ⟨U,hU,fun _ => hU,he⟩

theorem line (hl : Disk.Rotation.Line G ξ) : Disk.Rotation.Line G (fun _ => G.vacuum) := by
  obtain ⟨U,hU,_,he⟩ := hl
  exact ⟨U,hU,fun _ => hU,he⟩

open Critical MeasureTheory NonGaussian StatisticalMechanics

def Ready (G : Ground H) :=
  ∃ l₀ δ C : ℝ, 0 < l₀ ∧ 0 < δ ∧ 0 ≤ C ∧
    Setting G (fun _ => G.vacuum) 0 C ∧ Hinge.Priced G.vacuum (planeNet G.net) l₀ δ C

theorem ready [TopologicalSpace.SeparableSpace H] [V.NeBot]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    (q : Lower.Source G τ V) (hv : Corner.Circles G)
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto τ U atTop) (hV : V ≤ Light.mesh U)
    (hg : Edge.Regional G) (ha : ∃ B, 1 ≤ B ∧ Hinge.AxialBound G (1/200) B) : Ready G := by
  obtain ⟨C,hC,h⟩ := free q hg
  obtain ⟨B,hB,hb⟩ := ha
  have v := UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit
  have hu := rotations hr
  have he := terminal ⟨q.planar,q.circles⟩ hr v hC.le h
  have hs := Chord.sweep (T := 0) (ξ := fun _ => G.vacuum) q v hu (Chord.cyclic q hv) v
    (show 0 < charge C by unfold charge; positivity) he
  have hd : Chord.limit ≤ 1/200 := by norm_num [Chord.limit]
  have hi := Hinge.priced hs (Hinge.reserve (T := 0) (ξ := fun _ => G.vacuum) (A := 1) (B := B) (δ := Strong.Chord.depth) (l₀ := Chord.limit) q hv hu hν ht hV
    (fun f a l w h₁ h₂ => hb f a l w h₁ ⟨h₂.1,h₂.2.trans hd⟩)
    (zero_le_one.trans hB) hd (prepared _ q.unit) q.unit)
  have hc : C ≤ 3*(8192*charge C) := by unfold charge; linarith only [hC]
  exact ⟨Chord.limit,Strong.Chord.depth,_,by norm_num [Chord.limit],by norm_num [Strong.Chord.depth],
    hC.le.trans hc,⟨⟨τ,V,⟨q⟩⟩,v,hu,line hl,hv,hC.le.trans hc,uniform_mono (uniform h) hc⟩,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Static
end
