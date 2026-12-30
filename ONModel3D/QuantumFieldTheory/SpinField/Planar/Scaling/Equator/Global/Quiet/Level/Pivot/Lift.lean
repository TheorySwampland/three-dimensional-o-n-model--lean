module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm.Rigid
import UniqueCFT.Conformal.Modular.Table.Translation
import UniqueCFT.Geometry.Wedge.Strong

/-! A local commutant inclusion for graphs. The outer frame can
be a little larger on the target side, so only the graph itself
needs to be crossed by the small translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Filter Loop.Time
open Rigid.Special.Axis.MagneticNet.Disk (shift_develop_image)
open UniqueCFT.Geometry.Pulse (plane continuous_plane)
open UniqueCFT.Geometry.Wedge (ToIdentity conjugate conjugate_commutant)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {A F K E : Set ℂ}

local notation "𝓜" => planeNet G.net

def Push (A F K : Set ℂ) :=
  ∃ v : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ closure F, z ∉ A → z + t • v ∈ K

theorem shifted_outer (q : Lower.Source G τ V) (he : IsCompact E)
    (hk : IsOpen K) (hn : K.Nonempty) {v : ℂ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ E, z + t • v ∈ K) :
    (𝓜 Eᶜ).commutant ≤ 𝓜 K := by
  have hu : ToIdentity (fun t : ℝ => translation q.translation (plane (t • v))) (𝓝[>] 0) := by
    have ht : Tendsto (fun t : ℝ => plane (t • v)) (𝓝[>] 0) (𝓝 0) := by
      have hh : Continuous (fun t : ℝ => plane (t • v)) :=
        continuous_plane.comp (continuous_id.smul continuous_const)
      simpa only [zero_smul,show plane 0 = 0 from rfl] using
        (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact q.translation.tendsto_op ht
  apply hu.closed
  filter_upwards [h] with t ht
  let e := Homeomorph.addRight (t • v)
  have hc := he.image e.continuous
  have hi : e '' E ⊆ K := image_subset_iff.mpr fun z hz => ht z hz
  have hb := q.outer hc.isBounded hk hn (hc.isClosed.closure_eq.subset.trans hi)
  have ho := he.isClosed.isOpen_compl
  rw [hc.isClosed.closure_eq,← image_compl_eq e.bijective] at hb
  rw [← conjugate_commutant,planeNet_open _ ho,translate_eq q.covariant,shift_develop_image]
  rw [planeNet_open _ (e.isOpenMap Eᶜ ho)] at hb
  exact hb

theorem Push.outer (h : Push A F K) (q : Lower.Source G τ V) (ha : IsOpen A)
    (hb : Bornology.IsBounded F) (hk : IsOpen K) (hn : K.Nonempty) :
    UniqueCFT.Entropy.PulseWord.Algebra.cap (𝓜 A) (𝓜 F).commutant ≤ 𝓜 K := by
  obtain ⟨v,hv⟩ := h
  have he : IsCompact (closure F \ A) := hb.isCompact_closure.diff ha
  refine le_trans (anti ?_) (shifted_outer q he hk hn (v := v)
    (hv.mono fun _ ht z hz => ht z hz.1 hz.2))
  have hu : (closure F \ A)ᶜ ⊆ A ∪ (closure F)ᶜ := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun h h' => hz ⟨h',h⟩
  refine (q.planar.isotone hu).trans ?_
  rw [Strong.Opening.union_net ⟨q.planar,q.circles⟩ ha isClosed_closure.isOpen_compl]
  exact join_mono le_rfl (q.planar.locality (disjoint_compl_left.mono_right subset_closure))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
