module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Integral.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Ledger.Bound
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity

/-! Record the scale inequalities needed simultaneously in the frame and the placed chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Set Metric Real Biarc
open Latitude (belt widths)
open Refined.Cell (envelope Seam)
open Loop (patch)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Ledger (Bank balance amount)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {ξ : ℝ → H}
    {n : ℕ} {A h L l a b s C R θ κ u v t T D B γ q q' : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {e : Bool} {j : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

structure Size (C h L A : ℝ) : Prop where
  one : 1 ≤ C
  positive : 0 < h
  small : L ∈ Ioc (0:ℝ) (1/10^80)
  within : C*h ≤ L/2
  thin : (2000*L)^4 ≤ h^3
  stable : 2*C*(2000*L) ≤ 1
  supported : C*h ≤ A/10^10
  height : C^4*h^2 ≤ A^2/10^16
  scale : A ∈ Icc (L^2) (L/10^10)

theorem seam (m : Seamless 𝓜) (hs : 0 < s) (hh : 0 < h) (d : Rim n C h F) :
    Seam 𝓜 (frontier (s • F)) := by
  classical
  obtain ⟨K,hk,hf⟩ := d.covers hh
  suffices Transverse.Circles (frontier (s • F)) from this.seam m isClosed_frontier
  let g (j : ℂ × ℝ) := (s • j.1,s*j.2)
  refine ⟨K.image g,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact mul_pos hs (hk j hj)
  rw [frontier_scale hs]
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp (hf hw)
  refine mem_iUnion₂.mpr ⟨g i,Finset.mem_image_of_mem g hi,?_⟩
  change s • w ∈ sphere (s • i.1) (s*i.2)
  have hb : s • w ∈ s • sphere i.1 i.2 := ⟨w,hw,rfl⟩
  rwa [smul_sphere' hs.ne',Real.norm_of_nonneg hs.le] at hb

def value (G : Ground H) (x : H) (j : ℝ × ℝ) (E : Set ℂ) :=
  Tail.read G x (orbit j) (radius j) E - amount G x (orbit j • E)

def chart (j : ℝ × ℝ) := orbit j • envelope (radius j)

theorem price_nonneg (d : Size C h L A) (hD : 0 ≤ D) (hu : 0 ≤ u) :
    0 ≤ price A L D u u := by
  have hl := d.small.1
  have hw := zero_le_one.trans (Integral.log_one (show L ∈ Ioc (0:ℝ) 1 from
    ⟨hl,d.small.2.trans (by norm_num)⟩))
  unfold price
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
