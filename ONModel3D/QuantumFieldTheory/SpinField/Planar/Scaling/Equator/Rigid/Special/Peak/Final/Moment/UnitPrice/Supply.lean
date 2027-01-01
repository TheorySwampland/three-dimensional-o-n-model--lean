module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Equip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Remote.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the common shell size before choosing either interpolation or screening exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

theorem spatial (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ η > (0:ℝ), ∀ {g : Primitive.Control} (Y₀ : Shell ν B g), Y₀.η ≤ η →
      ∃ β ∈ Ioc (0:ℝ) (1/2), Distance.Available Y₀ β := by
  obtain ⟨j,hj,K₀,hK,C₀,hC,hk⟩ := Kernel.Remote.result hν hB
  refine ⟨min (j/8) (1/32),by positivity,?_⟩
  intro g Y₀ hη
  obtain ⟨δ,hδ,hd⟩ := Asymmetric.both hν hB Y₀
  obtain ⟨ε,hε,he⟩ := Separated.result hν hB Y₀
  have hu : min δ (1/2) ∈ Ioc (0:ℝ) δ := ⟨by positivity,min_le_left ..⟩
  obtain ⟨ha,hs⟩ := hd _ hu
  let β := min Y₀.η (min (min δ (1/2)/2) (ε/4))
  have hx := Y₀.small.1
  have hb : 0 < β := by unfold β; positivity
  have hy : β ≤ Y₀.η := min_le_left ..
  have hv : β ≤ min δ (1/2)/2 := min_le_of_right_le (min_le_left ..)
  have hw : β ≤ ε/4 := min_le_of_right_le (min_le_right ..)
  obtain ⟨hi,hl⟩ := le_min_iff.mp hη

  exact ⟨β,⟨hb,by linarith only [hy,hl]⟩,
    Distance.available Y₀ hB hν (by linarith only [hi]) (by linarith only [hl])
      hK hC hk ha hs (he ε ⟨hε,le_rfl⟩) ⟨hu.1,min_le_right ..⟩ hb hy
      (by linarith only [hv]) (by linarith only [hw])⟩

theorem supply (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A ≥ (1:ℝ), ∃ B₀ ≥ (1:ℝ), ∀ B ≥ B₀, ∃ η > (0:ℝ),
      ∀ {g : Primitive.Control} (Y₀ : Shell ν B g), Y₀.η ≤ η → Equipped Y₀ A := by
  obtain ⟨A,ho⟩ := Optics.constants hν
  obtain ⟨U,hu,hh⟩ := outer_moment hν
  obtain ⟨V,_,hv⟩ := tail_moment hν
  refine ⟨A,ho.price.1,max U (max V (Chart.plain A+1)),hu.trans (le_max_left ..),?_⟩
  intro B hB
  obtain ⟨hu',h⟩ := max_le_iff.mp hB
  obtain ⟨hv',hb⟩ := max_le_iff.mp h
  obtain ⟨η,hη,hg⟩ := spatial hν (hu.trans hu')
  refine ⟨η,hη,?_⟩
  intro g Y₀ hy
  have hh' : Y₀.σ ≤ 1/8 := by linarith only [Y₀.reserve,Y₀.small.2]
  obtain ⟨β,hβ,hd⟩ := hg Y₀ hy
  exact equipped ho hb (hu.trans hu') hh' hβ hd (hh hu' Y₀ hh') (hv hv' Y₀ hh')

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
