module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Turn

/-! Simultaneous prices of all coordinate reflections of a single outer pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act act_sub act_join act_box norm_act zero zero_act)

def orbit (β : ℝ) (μ : Collision.State) (a b z : Site) (R : ℕ) :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset Flip).Nonempty)
    (fun g => localStrength β μ (act g a) (act g b) z R)

theorem local_le (g : Flip) :
    localStrength β μ (act g a) (act g b) z R ≤ orbit β μ a b z R :=
  Finset.le_sup' (fun d => localStrength β μ (act d a) (act d b) z R) (Finset.mem_univ g)

theorem orbit_at (β : ℝ) (μ : Collision.State) (a b z : Site) (R : ℕ) :
    ∃ g : Flip, orbit β μ a b z R = localStrength β μ (act g a) (act g b) z R := by
  obtain ⟨g,_,hg⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset Flip).Nonempty)
    (fun d => localStrength β μ (act d a) (act d b) z R)
  exact ⟨g,hg⟩

def Reflected (β : ℝ) (μ : Collision.State) (a b : Site) (n J R : ℕ) (N : ℝ) :=
  ∀ g : Flip, ∀ s : ℕ, n ≤ s → s ≤ J*R →
    Strong β 128 (outer μ (dipole (act g a) (act g b))) s
      (N * (2 * ((s:ℝ)/R))^(95/32:ℝ))

theorem reflected (hn : 0 < n) (hC : 0 ≤ C)
    (ha : ∀ g : Flip, Available β μ (act g a) (act g b) n T C)
    (h : Best (orbit β μ a b) n T z R) (hN : 0 ≤ orbit β μ a b z R)
    (hm : 2*(J:ℝ)*R < margin T z) (g : Flip) :
    Reflected β μ (act g a-z) (act g b-z) n J R (orbit β μ a b z R) := by
  intro d s hs hs'
  have hz := (act_box d z T).mpr h.center
  have hd : margin T (act d z) = margin T z := by rw [margin,margin,norm_act]
  have hp : 0 < margin T (act d z) := hd.symm ▸ lt_of_le_of_lt (by positivity) hm
  have hu := hs'.trans (Best.inside hm)
  have hh := h.compare hn hN hz hs hu hp zero_le_two (by rw [hd]; linarith only [h.nonneg])
  let f := Local.Flip.join d g
  have ht := (ha f).price _ hz s hs hu
  rw [act_sub,act_sub,← act_join,← act_join]
  exact (strength_attained hC ht).2.weaken ((local_le f).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
