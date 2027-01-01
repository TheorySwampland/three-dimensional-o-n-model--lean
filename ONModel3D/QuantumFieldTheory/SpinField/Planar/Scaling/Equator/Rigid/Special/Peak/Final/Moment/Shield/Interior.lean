module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Change

/-! An increase supported at the inner endpoint acts on the outer endpoint by the same attenuation. The comparison of partition functions cancels the full size of the increase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean)


variable {Ω D I J : Finset Site} {a v : Site → ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}

theorem reverse_change (h : Shield.Screened Ω a R d ε) (ho : 0 ∈ Ω)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hr : box R ⊆ Ω)
    (hs : ∀ i ∉ box R, v i = 0) (hp : Paid I a X M) (hi : I ⊆ Ω) (hd : Disjoint I (box d)) :
    |mean Ω (a+v) X - mean Ω a X| ≤ ε * M := by
  let E := Ω ∩ box (8*R)
  have hs' : ∀ i ∉ Ω ∩ box R, v i = 0 :=
    fun i hn => hs i fun hm => hn (Finset.mem_inter.mpr ⟨hr hm,hm⟩)
  have hs₀ : ∀ i ∉ E, v i = 0 := fun i hn => hs' i fun hm =>
    hn (Finset.inter_subset_inter (Finset.Subset.refl _) (Cut.box_subset (by omega)) hm)
  have he : mean E a (fun σ => |Price.weight Ω v σ|) ≤ mean Ω a (Price.weight Ω v) := by
    simp only [abs_of_pos (Price.weight_pos Ω v _)]
    exact Shield.ratio_le ⟨0,ho⟩ Finset.inter_subset_left ha hv hs₀
  obtain ⟨k,hk,hc⟩ := h.pair
  have hb := hc _ _ _ _ (Charged.direct (Price.weight_bounded Ω v) (Price.weight_support Ω hs') he)
    (hp.charged_right hi hd hk)
  have hn : 0 < mean Ω a (Price.weight Ω v) := by
    rw [Shield.mean_weight]
    exact div_pos (Price.mass_pos _ _) (Price.mass_pos _ _)
  rw [show Shield.cov Ω a (Price.weight Ω v) X = Shield.cov Ω a X (Price.weight Ω v) by
        rw [Shield.cov,Shield.cov,mul_comm (Price.weight Ω v),mul_comm (mean _ _ (Price.weight Ω v))],
    Shield.cov_source,abs_mul,abs_of_pos hn,mul_right_comm ε] at hb
  exact le_of_mul_le_mul_right hb hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
